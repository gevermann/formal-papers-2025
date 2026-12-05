module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Peichl, Matěj Kuře, Wim Michiels,
   Tomáš Vyhlídal, "Integrated design of system structure and delayed resonator towards
   efficient non-collocated vibration absorption", arXiv:2505.23608 (v1),
   https://arxiv.org/abs/2505.23608v1, DOI: https://doi.org/10.1016/j.jsv.2025.119101. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2505_23608.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Structural Analysis of Non-Collocated Vibration Absorption

Structural matrix properties, steady-state harmonic phasor equivalence, three-subsystem dynamic
stiffness block decomposition, target-stage total absorber force, link elastic potential energy
bounds, invariance of target-stage maximal link energies with respect to absorber realization, and
general network transfer-function extension, formalized under standard Lean axioms from
`arXiv:2505.23608v1` (`main_revised.tex`).

## Main declarations

- `chainTridiagonal_isSymm`, `stiffnessMatrix_eq_decomp`, `dampingMatrix_eq_decomp`,
  `chainTridiagonal_hermitian_quadForm`, `dynamicStiffness_isUnit_of_pos_damping`,
  `resonatingDSM_isUnit_of_pos_damping`, `vibratingDSM_isUnit_of_pos_damping`,
  `targetDiagEntry_ne_zero_of_pos_damping`, `resonatingTransfer_ne_zero_of_pos_damping`
- `harmonicSignal_real_eq_harmonicCosine`, `isChainTrajectory_harmonic_iff_isPhasorBalance`,
  `phasor_displacement_eq`
- `total_absorber_force_normal_of_isUnit`, `total_absorber_force_marginal_of_isUnit`,
  `total_absorber_force_normal`, `total_absorber_force_marginal`, `total_absorber_force`,
  `undamped_resonatingTransfer_eq_zero_witness`
- `linkElasticEnergy_eq_mean_add_harmonic`, `sSup_linkElasticEnergy_eq_max`,
  `linkEnergyMax_stopped_resonating`, `linkEnergyMax_stopped_vibrating`,
  `linkEnergyMax_stopped_indep`, `control_authority_cannot_redistribute_link_energies`
- `networkTransferG1`, `networkTransferG2`, `network_stopped_iff_absorberForce`,
  `network_stopped_rel_disp_indep`, `network_absorberForce_eq_stoppedAbsorberForce`

## Source correspondence

- `main_revised.tex` lines 237–322 (Eqs. 1–11), lines 323–398 (Eqs. 12–27, Proposition 1),
  lines 402–465 (Eqs. 28–38, Proposition 2), lines 469–485 (Theorem 1, Corollary 1, Eq. 39 /
  Remark 1).
-/

public section

namespace Papers.arxiv_2505_23608

open scoped Matrix ComplexConjugate

private theorem mulVec_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) (v : n → ℂ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private theorem nonsing_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) (v : n → ℂ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private theorem isUnit_matrix_of_mulVec_inj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hinj : ∀ v : n → ℂ, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hAv⟩; exact hv (hinj v hAv)

/-! ### Chain Matrix Properties, Quadratic Form, and Positive-Damping Invertibility -/

/-- Symmetry of the fixed-fixed chain tridiagonal matrix. -/
theorem chainTridiagonal_isSymm {R : Type*} [AddGroup R] {d : ℕ} (w : Fin (d + 1) → R) :
    (chainTridiagonal w).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, chainTridiagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    by_cases h1 : i.val + 1 = j.val
    · simp [h1, show ¬ (j.val + 1 = i.val) by omega]
    · simp [h1]

/-- Upper-shift matrix placing interior link weights `w₁, ..., w_{d-1}` on the superdiagonal. -/
def chainSuperdiagShift {R : Type*} [Zero R] {d : ℕ}
    (w : Fin (d + 1) → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then w j.castSucc else 0

theorem chainSuperdiagShift_def {R : Type*} [Zero R] {d : ℕ} (w : Fin (d + 1) → R) :
    chainSuperdiagShift w =
      Matrix.of fun i j ↦ if i.val + 1 = j.val then w j.castSucc else 0 := by rfl

@[simp]
theorem chainSuperdiagShift_apply {R : Type*} [Zero R] {d : ℕ}
    (w : Fin (d + 1) → R) (i j : Fin d) :
    chainSuperdiagShift w i j = if i.val + 1 = j.val then w j.castSucc else 0 := by rfl

/-- Lower-shift matrix placing interior link weights `w₁, ..., w_{d-1}` on the subdiagonal. -/
def chainSubdiagShift {R : Type*} [Zero R] {d : ℕ}
    (w : Fin (d + 1) → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ if j.val + 1 = i.val then w i.castSucc else 0

theorem chainSubdiagShift_def {R : Type*} [Zero R] {d : ℕ} (w : Fin (d + 1) → R) :
    chainSubdiagShift w =
      Matrix.of fun i j ↦ if j.val + 1 = i.val then w i.castSucc else 0 := by rfl

@[simp]
theorem chainSubdiagShift_apply {R : Type*} [Zero R] {d : ℕ}
    (w : Fin (d + 1) → R) (i j : Fin d) :
    chainSubdiagShift w i j = if j.val + 1 = i.val then w i.castSucc else 0 := by rfl

/-- Decomposition of `chainTridiagonal w` into shifted diagonals minus off-diagonal shifts. -/
theorem chainTridiagonal_eq_decomp {R : Type*} [AddCommGroup R] {d : ℕ} (w : Fin (d + 1) → R) :
    chainTridiagonal w =
      Matrix.diagonal (fun i ↦ w i.castSucc) + Matrix.diagonal (fun i ↦ w i.succ) -
        chainSuperdiagShift w - chainSubdiagShift w := by
  ext i j
  simp only [chainTridiagonal_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
    chainSuperdiagShift_apply, chainSubdiagShift_apply]
  split_ifs with h1 h2 h3 <;> try omega
  · subst h1; abel
  all_goals abel

/-- Shifted-diagonal and off-diagonal shift decomposition of the chain stiffness matrix `K`. -/
theorem stiffnessMatrix_eq_decomp {d : ℕ} (P : MassSpringChain d) :
    P.stiffnessMatrix =
      Matrix.diagonal (fun i ↦ P.stiffness i.castSucc) +
        Matrix.diagonal (fun i ↦ P.stiffness i.succ) -
        chainSuperdiagShift P.stiffness - chainSubdiagShift P.stiffness := by
  rw [MassSpringChain.stiffnessMatrix_def, chainTridiagonal_eq_decomp]

/-- Shifted-diagonal and off-diagonal shift decomposition of the chain damping matrix `C`. -/
theorem dampingMatrix_eq_decomp {d : ℕ} (P : MassSpringChain d) :
    P.dampingMatrix =
      Matrix.diagonal (fun i ↦ P.damping i.castSucc) +
        Matrix.diagonal (fun i ↦ P.damping i.succ) -
        chainSuperdiagShift P.damping - chainSubdiagShift P.damping := by
  rw [MassSpringChain.dampingMatrix_def, chainTridiagonal_eq_decomp]

/-- Complex symmetry (`Aᵀ = A`) of the primary chain dynamic stiffness matrix `A(ω)`. -/
theorem dynamicStiffness_isSymm {d : ℕ} (P : MassSpringChain d) (ω : ℝ) :
    (P.dynamicStiffness ω).IsSymm := by
  ext i j
  have hC := congr_fun (congr_fun (chainTridiagonal_isSymm P.damping) i) j
  have hK := congr_fun (congr_fun (chainTridiagonal_isSymm P.stiffness) i) j
  simp only [Matrix.transpose_apply] at hC hK ⊢
  rw [MassSpringChain.dynamicStiffness_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.dampingMatrix_apply,
    MassSpringChain.stiffnessMatrix_apply, MassSpringChain.stiffnessMatrix_apply, hC, hK]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Hermitian quadratic form identity expressing `v* (chainTridiagonal w) v` as the weighted sum
of squared link-extension norms across all `d + 1` links. -/
theorem chainTridiagonal_hermitian_quadForm {d : ℕ} (w : Fin (d + 1) → ℝ) (v : Fin d → ℂ) :
    (∑ i : Fin d, ∑ j : Fin d, star (v i) * ((chainTridiagonal w i j : ℝ) : ℂ) * v j) =
      ((∑ ℓ : Fin (d + 1), w ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) := by
  let a : Fin (d + 1) → ℂ := fun ℓ ↦ if h : ℓ.val < d then v ⟨ℓ.val, h⟩ else 0
  let b : Fin (d + 1) → ℂ := fun ℓ ↦ if h : 0 < ℓ.val then v ⟨ℓ.val - 1, by omega⟩ else 0
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
  have hR : ((∑ ℓ : Fin (d + 1), w ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) =
      (∑ ℓ, (w ℓ : ℂ) * star (a ℓ) * a ℓ) + (∑ ℓ, (w ℓ : ℂ) * star (b ℓ) * b ℓ) -
        (∑ ℓ, (w ℓ : ℂ) * star (b ℓ) * a ℓ) - (∑ ℓ, (w ℓ : ℂ) * star (a ℓ) * b ℓ) := by
    push_cast; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hnorm, linkExtension_def]
    change (w ℓ : ℂ) * (star (a ℓ - b ℓ) * (a ℓ - b ℓ)) = _; rw [star_sub]; ring
  have h1 : (∑ ℓ, (w ℓ : ℂ) * star (a ℓ) * a ℓ) =
      ∑ i : Fin d, star (v i) * (w i.castSucc : ℂ) * v i := by
    rw [Fin.sum_univ_castSucc]; simp only [show a (Fin.last d) = 0 by simp [a], star_zero, mul_zero,
      add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show a i.castSucc = v i by simp [a, i.isLt]]; ring
  have h2 : (∑ ℓ, (w ℓ : ℂ) * star (b ℓ) * b ℓ) =
      ∑ i : Fin d, star (v i) * (w i.succ : ℂ) * v i := by
    rw [Fin.sum_univ_succ]; simp only [show b 0 = 0 by simp [b], star_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show b i.succ = v i by simp [b]]; ring
  have h3 : (∑ ℓ, (w ℓ : ℂ) * star (b ℓ) * a ℓ) =
      ∑ i : Fin d, ∑ j : Fin d, star (v i) * ((chainSuperdiagShift w i j : ℝ) : ℂ) * v j := by
    rw [Fin.sum_univ_succ, show (w 0 : ℂ) * star (b 0) * a 0 = 0 by simp [b], zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show b i.succ = v i by simp [b]]
    by_cases hlt : i.val + 1 < d
    · rw [show a i.succ = v ⟨i.val + 1, hlt⟩ by simp [a, hlt],
        Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
      · simp only [chainSuperdiagShift_apply, ↓reduceIte]
        rw [show (⟨i.val + 1, hlt⟩ : Fin d).castSucc = i.succ by ext; rfl]; ring
      · intro j _ hj
        simp [chainSuperdiagShift_apply, show i.val + 1 ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [show a i.succ = 0 by simp [a, hlt], mul_zero, eq_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [chainSuperdiagShift_apply, show i.val + 1 ≠ j.val by omega]
  have h4 : (∑ ℓ, (w ℓ : ℂ) * star (a ℓ) * b ℓ) =
      ∑ i : Fin d, ∑ j : Fin d, star (v i) * ((chainSubdiagShift w i j : ℝ) : ℂ) * v j := by
    rw [Fin.sum_univ_castSucc,
      show (w (Fin.last d) : ℂ) * star (a (Fin.last d)) * b (Fin.last d) = 0 by simp [a], add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show a i.castSucc = v i by simp [a, i.isLt]]
    by_cases hpos : 0 < i.val
    · rw [show b i.castSucc = v ⟨i.val - 1, by omega⟩ by
        dsimp only [b]; simp only [Fin.val_castSucc, hpos, ↓reduceDIte],
        Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp only [chainSubdiagShift_apply, show (⟨i.val - 1, by omega⟩ : Fin d).val + 1 = i.val by
          dsimp; omega, ↓reduceIte]; ring
      · intro j _ hj
        simp [chainSubdiagShift_apply,
          show j.val + 1 ≠ i.val from fun _ ↦ hj (Fin.ext (by dsimp; omega))]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [show b i.castSucc = 0 by dsimp only [b]; simp only [Fin.val_castSucc, hpos, ↓reduceDIte],
        mul_zero, eq_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [chainSubdiagShift_apply, show j.val + 1 ≠ i.val by omega]
  have hdiag : ∀ (f : Fin d → ℝ) (i : Fin d), star (v i) * (f i : ℂ) * v i =
      ∑ j : Fin d, star (v i) * ((Matrix.diagonal f i j : ℝ) : ℂ) * v j := fun f i ↦ by
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hR, h1, h2, h3, h4]
  simp_rw [hdiag (fun k ↦ w k.castSucc), hdiag (fun k ↦ w k.succ),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chainTridiagonal_eq_decomp]; simp only [Matrix.sub_apply, Matrix.add_apply]; push_cast; ring

private theorem eq_zero_of_linkExtension_eq_zero {d : ℕ} {v : Fin d → ℂ}
    (hlink : ∀ ℓ : Fin (d + 1), linkExtension v ℓ = 0) : v = 0 := by
  suffices ∀ n : ℕ, (hn : n < d) → v ⟨n, hn⟩ = 0 by ext i; exact this i.val i.isLt
  intro n; induction n with
  | zero =>
    intro hn; have h0 := hlink ⟨0, Nat.zero_lt_succ d⟩
    rw [linkExtension_def] at h0; simpa [hn] using h0
  | succ k ih =>
    intro hn; have hk := hlink ⟨k + 1, lt_trans hn (Nat.lt_succ_self d)⟩
    rw [linkExtension_def] at hk; simpa [hn, ih (Nat.lt_of_succ_lt hn)] using hk

/-- Under strictly positive viscous damping on every link and nonzero excitation frequency `ω ≠ 0`,
the primary chain dynamic stiffness matrix `A(ω)` is invertible. -/
theorem dynamicStiffness_isUnit_of_pos_damping {d : ℕ} (P : MassSpringChain d)
    {ω : ℝ} (hω : ω ≠ 0) (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) :
    IsUnit (P.dynamicStiffness ω) := by
  refine isUnit_matrix_of_mulVec_inj fun v hv ↦ ?_
  have hquad : dotProduct (star v) (P.dynamicStiffness ω *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have hexp : dotProduct (star v) (P.dynamicStiffness ω *ᵥ v) =
      -((ω : ℂ) ^ 2 * ((∑ i : Fin d, P.mass i * ‖v i‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (ω : ℂ) * ((∑ ℓ, P.damping ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) +
        ((∑ ℓ, P.stiffness ℓ * ‖linkExtension v ℓ‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, star z * z = (‖z‖ : ℂ) ^ 2 := fun z ↦ by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        Complex.star_def]
    have hM : (∑ i : Fin d, ∑ j : Fin d,
        star (v i) * ((if i = j then P.mass i else 0 : ℝ) : ℂ) * v j) =
        ((∑ i : Fin d, P.mass i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        calc star (v i) * (P.mass i : ℂ) * v i = (P.mass i : ℂ) * (star (v i) * v i) := by ring
          _ = (P.mass i : ℂ) * (‖v i‖ : ℂ) ^ 2 := by rw [hnorm]
      · intro j _ hj; simp [Ne.symm hj]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [← chainTridiagonal_hermitian_quadForm P.damping v,
      ← chainTridiagonal_hermitian_quadForm P.stiffness v, ← hM]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, MassSpringChain.dynamicStiffness_apply,
      MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have him := congr_arg Complex.im hquad
  rw [hexp, ← Complex.ofReal_pow] at him
  simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_im, one_mul, mul_zero, zero_mul, add_zero, zero_add,
    neg_zero] at him
  have hsum_zero := (mul_eq_zero.mp him).resolve_left hω
  refine eq_zero_of_linkExtension_eq_zero fun ℓ ↦ ?_
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    mul_nonneg (le_of_lt (hc k)) (sq_nonneg _))).mp hsum_zero ℓ (Finset.mem_univ ℓ)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hc ℓ))))

private def resonatingChain {d : ℕ} (P : MassSpringChain d) (s : Fin d) :
    MassSpringChain s.val where
  mass i := P.mass ⟨i.val, lt_trans i.isLt s.isLt⟩
  damping ℓ := P.damping ⟨ℓ.val, by omega⟩
  stiffness ℓ := P.stiffness ⟨ℓ.val, by omega⟩

private def vibratingChain {d : ℕ} (P : MassSpringChain d) (s : Fin d) :
    MassSpringChain (d - 1 - s.val) where
  mass j := P.mass ⟨s.val + 1 + j.val, by omega⟩
  damping ℓ := P.damping ⟨s.val + 1 + ℓ.val, by omega⟩
  stiffness ℓ := P.stiffness ⟨s.val + 1 + ℓ.val, by omega⟩

private theorem resonatingDSM_eq_resonatingChain {d : ℕ} (P : MassSpringChain d)
    (s : Fin d) (ω : ℝ) :
    P.resonatingDSM s ω = (resonatingChain P s).dynamicStiffness ω := by
  ext i j
  simp only [MassSpringChain.resonatingDSM_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
    chainTridiagonal_apply, resonatingChain]
  have heq : (⟨i.val, lt_trans i.isLt s.isLt⟩ : Fin d) = ⟨j.val, lt_trans j.isLt s.isLt⟩ ↔ i = j :=
    ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by subst h; rfl⟩
  simp only [heq]; split_ifs <;> rfl

private theorem vibratingDSM_eq_vibratingChain {d : ℕ} (P : MassSpringChain d)
    (s : Fin d) (ω : ℝ) :
    P.vibratingDSM s ω = (vibratingChain P s).dynamicStiffness ω := by
  ext i j
  simp only [MassSpringChain.vibratingDSM_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
    chainTridiagonal_apply, vibratingChain]
  have heq : (⟨s.val + 1 + i.val, by omega⟩ : Fin d) = ⟨s.val + 1 + j.val, by omega⟩ ↔ i = j :=
    ⟨fun h ↦ Fin.ext (by have := Fin.mk.inj h; omega), fun h ↦ by subst h; rfl⟩
  have hsub : s.val + 1 + j.val + 1 = s.val + 1 + i.val ↔ j.val + 1 = i.val := by omega
  have hsup : s.val + 1 + i.val + 1 = s.val + 1 + j.val ↔ i.val + 1 = j.val := by omega
  simp only [heq, hsub, hsup]
  split_ifs with h1 h2 h3
  · simp only [Fin.castSucc_mk, Fin.val_castSucc, Fin.succ,
      show ∀ x : ℕ, s.val + 1 + (x + 1) = s.val + 1 + x + 1 from fun _ ↦ by omega]
  all_goals rfl

/-- Invertibility of `A_R(ω)` under positive viscous damping and `ω ≠ 0`. -/
theorem resonatingDSM_isUnit_of_pos_damping {d : ℕ} (P : MassSpringChain d) (s : Fin d)
    {ω : ℝ} (hω : ω ≠ 0) (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) :
    IsUnit (P.resonatingDSM s ω) := by
  rw [resonatingDSM_eq_resonatingChain]
  exact dynamicStiffness_isUnit_of_pos_damping (resonatingChain P s) hω fun _ ↦ hc _

/-- Invertibility of `A_V(ω)` under positive viscous damping and `ω ≠ 0`. -/
theorem vibratingDSM_isUnit_of_pos_damping {d : ℕ} (P : MassSpringChain d) (s : Fin d)
    {ω : ℝ} (hω : ω ≠ 0) (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) :
    IsUnit (P.vibratingDSM s ω) := by
  rw [vibratingDSM_eq_vibratingChain]
  exact dynamicStiffness_isUnit_of_pos_damping (vibratingChain P s) hω fun _ ↦ hc _

/-- Non-vanishing of `a_{s,s}(ω)` under positive viscous damping and `ω ≠ 0`. -/
theorem targetDiagEntry_ne_zero_of_pos_damping {d : ℕ} (P : MassSpringChain d) (s : Fin d)
    {ω : ℝ} (hω : ω ≠ 0) (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) :
    P.targetDiagEntry s ω ≠ 0 := by
  intro hzero; have him := congr_arg Complex.im hzero
  rw [MassSpringChain.targetDiagEntry_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
    chainTridiagonal_diag, chainTridiagonal_diag, ← Complex.ofReal_pow] at him
  simp only [↓reduceIte, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, one_mul, mul_zero,
    zero_mul, add_zero, zero_add, neg_zero] at him
  exact mul_ne_zero hω (ne_of_gt (add_pos (hc s.castSucc) (hc s.succ))) him

/-- Explicit sparse coordinate formula for the resonating coupling vector `a_R(ω)`. -/
theorem resonatingCoupling_eq {d : ℕ} (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (i : Fin s.val) :
    P.resonatingCoupling s ω i =
      if i.val + 1 = s.val then
        -(Complex.I * (ω : ℂ) * (P.damping s.castSucc : ℂ) + (P.stiffness s.castSucc : ℂ))
      else 0 := by
  simp only [MassSpringChain.resonatingCoupling_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
    chainTridiagonal_apply]
  have hne : (⟨i.val, lt_trans i.isLt s.isLt⟩ : Fin d) ≠ s :=
    fun h ↦ Nat.ne_of_lt i.isLt (Fin.mk.inj h)
  simp only [hne, ↓reduceIte, show ¬ (s.val + 1 = i.val) by omega]
  split_ifs; · push_cast; ring
  · simp

/-- Explicit sparse coordinate formula for the vibrating coupling vector `a_V(ω)`. -/
theorem vibratingCoupling_eq {d : ℕ} (P : MassSpringChain d) (s : Fin d) (ω : ℝ)
    (j : Fin (d - 1 - s.val)) :
    P.vibratingCoupling s ω j =
      if j.val = 0 then
        -(Complex.I * (ω : ℂ) * (P.damping s.succ : ℂ) + (P.stiffness s.succ : ℂ))
      else 0 := by
  simp only [MassSpringChain.vibratingCoupling_apply, MassSpringChain.dynamicStiffness_apply,
    MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
    chainTridiagonal_apply]
  have hne : (⟨s.val + 1 + j.val, by omega⟩ : Fin d) ≠ s :=
    fun h ↦ by have := Fin.mk.inj h; omega
  simp only [hne, ↓reduceIte, show s.val + 1 = s.val + 1 + j.val ↔ j.val = 0 by omega,
    show ¬ (s.val + 1 + j.val + 1 = s.val) by omega]
  split_ifs with hj0
  · have hcs : (⟨s.val + 1 + j.val, by omega⟩ : Fin d).castSucc = s.succ := by
      ext; simp [Fin.succ, hj0]
    rw [hcs]; push_cast; ring
  · simp

private theorem link_impedance_ne_zero {ω c k : ℝ} (hω : ω ≠ 0) (hc : 0 < c) :
    -(Complex.I * (ω : ℂ) * (c : ℂ) + (k : ℂ)) ≠ 0 := by
  intro hz; have him := congr_arg Complex.im hz
  simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, one_mul, mul_zero,
    add_zero, zero_add, neg_eq_zero] at him
  exact mul_ne_zero hω (ne_of_gt hc) him

/-- Under positive viscous damping and `ω ≠ 0`, `a_R(ω)ᵀ A_R(ω)⁻¹ D_a ≠ 0` for `p < s`. -/
theorem resonatingTransfer_ne_zero_of_pos_damping {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) :
    P.resonatingTransfer p s ω ≠ 0 := by
  intro hzero
  have hAR := resonatingDSM_isUnit_of_pos_damping P s hω hc
  set u : Fin s.val → ℂ := (P.resonatingDSM s ω)⁻¹ *ᵥ resonatingInput ℂ p s
  have hu_eq : P.resonatingDSM s ω *ᵥ u = resonatingInput ℂ p s := mulVec_nonsing_inv hAR _
  have hs_pos : 0 < s.val := Nat.lt_of_le_of_lt (Nat.zero_le p.val) hp
  have hu_last : u ⟨s.val - 1, by omega⟩ = 0 := by
    rw [MassSpringChain.resonatingTransfer_def] at hzero
    change dotProduct (P.resonatingCoupling s ω) u = 0 at hzero
    rw [dotProduct, Finset.sum_eq_single ⟨s.val - 1, by omega⟩] at hzero
    · rw [resonatingCoupling_eq] at hzero
      have hlast : (⟨s.val - 1, by omega⟩ : Fin s.val).val + 1 = s.val := by dsimp; omega
      simp only [hlast, ↓reduceIte] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (link_impedance_ne_zero hω (hc s.castSucc))
    · intro i _ hi; rw [resonatingCoupling_eq]
      simp [show i.val + 1 ≠ s.val from fun h ↦ hi (Fin.ext (by dsimp; omega))]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hu_tail : ∀ m ≤ s.val - 1, ∀ r : ℕ, r = s.val - 1 - m → p.val ≤ r →
      (hr : r < s.val) → u ⟨r, hr⟩ = 0 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm_le r hr_eq hpr hr
      by_cases hm0 : m = 0
      · subst hm0; have : (⟨r, hr⟩ : Fin s.val) = ⟨s.val - 1, by omega⟩ := by ext; dsimp; omega
        rw [this]; exact hu_last
      · have hr1_lt : r + 1 < s.val := by omega
        have hrow := congr_fun hu_eq ⟨r + 1, hr1_lt⟩
        rw [resonatingInput_apply] at hrow
        have hne_p : (⟨r + 1, hr1_lt⟩ : Fin s.val).val ≠ p.val := by dsimp; omega
        simp only [hne_p, ↓reduceIte, Matrix.mulVec, dotProduct] at hrow
        rw [Finset.sum_eq_single ⟨r, hr⟩] at hrow
        · refine (mul_eq_zero.mp hrow).resolve_left fun hcoef ↦ ?_
          have him := congr_arg Complex.im hcoef
          simp only [MassSpringChain.resonatingDSM_apply, MassSpringChain.dynamicStiffness_apply,
            MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
            chainTridiagonal_apply] at him
          have hne_idx : (⟨r + 1, lt_trans hr1_lt s.isLt⟩ : Fin d) ≠ ⟨r, lt_trans hr s.isLt⟩ :=
            fun h ↦ by have := Fin.mk.inj h; omega
          simp only [hne_idx, ↓reduceIte, Complex.add_im, Complex.neg_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
            one_mul, mul_zero, add_zero, zero_add, mul_neg, neg_eq_zero] at him
          exact mul_ne_zero hω (ne_of_gt (hc _)) him
        · intro j _ hj
          by_cases hj_gt : r < j.val
          · simp [ih (s.val - 1 - j.val) (by omega) (by omega) j.val (by omega) (by omega) j.isLt]
          · have hj_lt : j.val < r := by
              rcases Nat.lt_trichotomy j.val r with hlt | heq | hgt
              · exact hlt
              · exact absurd (Fin.ext heq) hj
              · exact absurd hgt hj_gt
            simp only [MassSpringChain.resonatingDSM_apply, MassSpringChain.dynamicStiffness_apply,
              MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
              chainTridiagonal_apply]
            have hne1 : (⟨r + 1, lt_trans hr1_lt s.isLt⟩ : Fin d) ≠
                ⟨j.val, lt_trans j.isLt s.isLt⟩ := fun h ↦ by have := Fin.mk.inj h; omega
            simp [hne1, Nat.ne_of_lt hj_lt, show ¬ (r + 1 + 1 = j.val) by omega]
        · intro habs; exact absurd (Finset.mem_univ _) habs
  have hu_ge_p : ∀ j : Fin s.val, p.val ≤ j.val → u j = 0 := fun j hjp ↦
    hu_tail (s.val - 1 - j.val) (by omega) j.val (by omega) hjp j.isLt
  let uPre : Fin p.val → ℂ := fun i ↦ u ⟨i.val, lt_trans i.isLt hp⟩
  have huPre_eq : (resonatingChain P p).dynamicStiffness ω *ᵥ uPre = 0 := by
    ext i; rw [← resonatingDSM_eq_resonatingChain P p ω]
    have hrow := congr_fun hu_eq ⟨i.val, lt_trans i.isLt hp⟩; rw [resonatingInput_apply] at hrow
    simp only [Nat.ne_of_lt i.isLt, ↓reduceIte, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
    rw [← hrow]
    let g : Fin p.val → ℂ := fun k ↦ P.resonatingDSM p ω i k * uPre k
    let f : Fin s.val → ℂ := fun j ↦ if h : j.val < p.val then g ⟨j.val, h⟩ else 0
    change ∑ k : Fin p.val, g k = ∑ j : Fin s.val, P.resonatingDSM s ω ⟨i.val, _⟩ j * u j
    have hsplit : (∑ j : Fin s.val, P.resonatingDSM s ω ⟨i.val, lt_trans i.isLt hp⟩ j * u j) =
        ∑ j : Fin s.val, f j := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.val < p.val
      · simp [f, g, hj, uPre, MassSpringChain.resonatingDSM_apply]
      · simp [f, hj, hu_ge_p j (Nat.le_of_not_lt hj)]
    rw [hsplit]
    let sPre : Finset (Fin s.val) := Finset.univ.filter fun j ↦ j.val < p.val
    have hsub : (∑ j : Fin s.val, f j) = ∑ j ∈ sPre, f j :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
        simp [f, show ¬ j.val < p.val by simpa [sPre] using hj]).symm
    rw [hsub]
    exact Finset.sum_bij (fun (k : Fin p.val) _ ↦ (⟨k.val, lt_trans k.isLt hp⟩ : Fin s.val))
      (fun k _ ↦ by simp [sPre, k.isLt]) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ by dsimp only [f]; simp [k.isLt])
  have hAp := dynamicStiffness_isUnit_of_pos_damping (resonatingChain P p) hω fun _ ↦ hc _
  have huPre_zero : uPre = 0 := by
    have := nonsing_inv_mulVec hAp uPre; rw [huPre_eq, Matrix.mulVec_zero] at this; exact this.symm
  have hu_all_zero : u = 0 := by
    ext j; by_cases hlt : j.val < p.val
    · exact congr_fun huPre_zero ⟨j.val, hlt⟩
    · exact hu_ge_p j (Nat.le_of_not_lt hlt)
  rw [hu_all_zero, Matrix.mulVec_zero] at hu_eq
  have h1 := congr_fun hu_eq ⟨p.val, hp⟩; simp at h1

/-! ### Time-to-Phasor Steady-State Equivalence -/

/-- A real amplitude `fBar` viewed as a complex phasor generates the cosine `fBar cos(ω t)`. -/
theorem harmonicSignal_real_eq_harmonicCosine (fBar ω t : ℝ) :
    harmonicSignal (fBar : ℂ) ω t = harmonicCosine fBar ω t := by
  rw [harmonicSignal_apply, harmonicCosine_apply, Complex.re_ofReal_mul]
  have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

private theorem harmonicSignal_add (F₁ F₂ : ℂ) (ω t : ℝ) :
    harmonicSignal (F₁ + F₂) ω t = harmonicSignal F₁ ω t + harmonicSignal F₂ ω t := by
  simp [harmonicSignal_apply, add_mul]

private theorem harmonicSignal_sub (F₁ F₂ : ℂ) (ω t : ℝ) :
    harmonicSignal (F₁ - F₂) ω t = harmonicSignal F₁ ω t - harmonicSignal F₂ ω t := by
  simp [harmonicSignal_apply, sub_mul]

private theorem harmonicSignal_real_mul (r : ℝ) (F : ℂ) (ω t : ℝ) :
    harmonicSignal ((r : ℂ) * F) ω t = r * harmonicSignal F ω t := by
  rw [harmonicSignal_apply, harmonicSignal_apply, mul_assoc, Complex.re_ofReal_mul]

private theorem harmonicSignal_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (ω t : ℝ) :
    harmonicSignal (∑ i ∈ s, f i) ω t = ∑ i ∈ s, harmonicSignal (f i) ω t := by
  induction s using Finset.cons_induction with
  | empty => simp [harmonicSignal_apply]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, harmonicSignal_add, ih]

/-- Time derivative of `harmonicSignal F ω` equals `harmonicSignal (i ω F) ω`. -/
theorem hasDerivAt_harmonicSignal (F : ℂ) (ω t : ℝ) :
    HasDerivAt (harmonicSignal F ω) (harmonicSignal (Complex.I * (ω : ℂ) * F) ω t) t := by
  have ht : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (((ht.const_mul (Complex.I * (ω : ℂ))).cexp).const_mul F)
  have hfun : (Complex.reCLM ∘ fun τ : ℝ ↦
      F * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) = harmonicSignal F ω := by
    ext τ; simp [harmonicSignal_apply]
  have hval : Complex.reCLM (F * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      (Complex.I * (ω : ℂ) * 1))) = harmonicSignal (Complex.I * (ω : ℂ) * F) ω t := by
    simp only [Complex.reCLM_apply, harmonicSignal_apply]; congr 1; ring
  rw [hfun, hval] at hre; exact hre

/-- Differentiability of `harmonicSignal F ω`. -/
theorem differentiable_harmonicSignal (F : ℂ) (ω : ℝ) :
    Differentiable ℝ (harmonicSignal F ω) :=
  fun t ↦ (hasDerivAt_harmonicSignal F ω t).differentiableAt

/-- First derivative formula for `harmonicSignal F ω`. -/
theorem deriv_harmonicSignal (F : ℂ) (ω : ℝ) :
    deriv (harmonicSignal F ω) = harmonicSignal (Complex.I * (ω : ℂ) * F) ω := by
  ext t; exact (hasDerivAt_harmonicSignal F ω t).deriv

/-- Second derivative formula for `harmonicSignal F ω`. -/
theorem deriv_deriv_harmonicSignal (F : ℂ) (ω t : ℝ) :
    deriv (deriv (harmonicSignal F ω)) t = harmonicSignal (-((ω : ℂ) ^ 2) * F) ω t := by
  rw [deriv_harmonicSignal, deriv_harmonicSignal]; congr 1
  calc Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) * F)
      = Complex.I ^ 2 * (ω : ℂ) ^ 2 * F := by ring
    _ = -((ω : ℂ) ^ 2) * F := by rw [Complex.I_sq]; ring

/-- For `ω ≠ 0`, two complex phasors generate identical real harmonic signals at all times `t` if
and only if the phasors are equal. -/
theorem harmonicSignal_eq_iff {F₁ F₂ : ℂ} {ω : ℝ} (hω : ω ≠ 0) :
    (∀ t : ℝ, harmonicSignal F₁ ω t = harmonicSignal F₂ ω t) ↔ F₁ = F₂ := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  have hz : ∀ t : ℝ, harmonicSignal (F₁ - F₂) ω t = 0 := fun t ↦ by
    rw [harmonicSignal_sub, h t, sub_self]
  have hre : (F₁ - F₂).re = 0 := by simpa [harmonicSignal_apply] using hz 0
  have him : (F₁ - F₂).im = 0 := by
    have hpi := hz (Real.pi / (2 * ω))
    rw [harmonicSignal_apply] at hpi
    have harg : Complex.I * (ω : ℂ) * ((Real.pi / (2 * ω) : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      have hreal : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp
      calc Complex.I * (ω : ℂ) * ((Real.pi / (2 * ω) : ℝ) : ℂ)
          = ((ω * (Real.pi / (2 * ω)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by rw [hreal]
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi
    simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add,
      Complex.mul_I_re, neg_eq_zero] at hpi
    exact hpi
  exact sub_eq_zero.mp (Complex.ext hre him)

/-- Equivalence between the time-domain second-order chain ODE for `ω`-harmonic trajectories and
the frequency-domain dynamic stiffness phasor equation `A(ω) x⃗ = B_d f⃗_d + B_a f⃗_a`. -/
theorem isChainTrajectory_harmonic_iff_isPhasorBalance {d : ℕ}
    (P : MassSpringChain d) (p : Fin d) {ω : ℝ} (hω : ω ≠ 0)
    (fdVec faVec : ℂ) (xVec : Fin d → ℂ) :
    IsChainTrajectory P p (harmonicSignal fdVec ω) (harmonicSignal faVec ω)
        (fun t i ↦ harmonicSignal (xVec i) ω t) ↔
      IsPhasorBalance P p ω fdVec faVec xVec := by
  rw [isChainTrajectory_def, isPhasorBalance_iff]
  have hdiff1 : ∀ i : Fin d, Differentiable ℝ (harmonicSignal (xVec i) ω) :=
    fun i ↦ differentiable_harmonicSignal (xVec i) ω
  have hdiff2 : ∀ i : Fin d, Differentiable ℝ (deriv (harmonicSignal (xVec i) ω)) :=
    fun i ↦ by rw [deriv_harmonicSignal]; exact differentiable_harmonicSignal _ ω
  have hlhs : ∀ t : ℝ, ∀ i : Fin d,
      (P.massMatrix *ᵥ (fun j ↦ deriv (deriv (harmonicSignal (xVec j) ω)) t) +
          P.dampingMatrix *ᵥ (fun j ↦ deriv (harmonicSignal (xVec j) ω) t) +
          P.stiffnessMatrix *ᵥ (fun j ↦ harmonicSignal (xVec j) ω t)) i =
        harmonicSignal ((P.dynamicStiffness ω *ᵥ xVec) i) ω t := by
    intro t i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [harmonicSignal_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_deriv_harmonicSignal, deriv_harmonicSignal, ← harmonicSignal_real_mul,
      ← harmonicSignal_real_mul, ← harmonicSignal_real_mul, ← harmonicSignal_add,
      ← harmonicSignal_add]
    congr 1; rw [MassSpringChain.dynamicStiffness_apply, MassSpringChain.massMatrix_apply]; ring
  have hrhs : ∀ t : ℝ, ∀ i : Fin d,
      (harmonicSignal fdVec ω t • disturbanceInput ℝ d +
          harmonicSignal faVec ω t • absorberInput ℝ p) i =
        harmonicSignal ((fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p) i) ω t := by
    intro t i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, disturbanceInput_apply,
      absorberInput_apply]
    rw [harmonicSignal_add]; congr 1 <;> split_ifs <;> simp
  refine ⟨fun ⟨_, _, hode⟩ ↦ ?_, fun hbal ↦ ⟨hdiff1, hdiff2, fun t ↦ ?_⟩⟩
  · ext i; exact (harmonicSignal_eq_iff hω).mp fun t ↦ by
      rw [← hlhs t i, ← hrhs t i]; exact congr_fun (hode t) i
  · ext i; rw [hlhs t i, hrhs t i, hbal]

/-- Dot product against `extendedBasis ℂ d (i.val + 1)` extracts the `i`-th coordinate. -/
@[simp]
theorem dotProduct_extendedBasis_succ {d : ℕ} (i : Fin d) (v : Fin d → ℂ) :
    dotProduct (extendedBasis ℂ d (i.val + 1)) v = v i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [extendedBasis_apply]
  · intro j _ hj; simp [extendedBasis_apply, show j.val ≠ i.val from fun h ↦ hj (Fin.ext h)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Coordinate formula for the displacement phasor `x⃗_i` of mass `m_i` in terms of `A(ω)⁻¹`. -/
theorem phasor_displacement_eq {d : ℕ} (P : MassSpringChain d) (p : Fin d) (ω : ℝ)
    (fdVec faVec : ℂ) (xVec : Fin d → ℂ)
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec)
    (hUnit : IsUnit (P.dynamicStiffness ω)) (i : Fin d) :
    xVec i = dotProduct (extendedBasis ℂ d (i.val + 1))
      ((P.dynamicStiffness ω)⁻¹ *ᵥ
        (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p)) := by
  rw [dotProduct_extendedBasis_succ]
  rw [isPhasorBalance_iff] at hBal
  have hx := nonsing_inv_mulVec hUnit xVec; rw [hBal] at hx; exact (congr_fun hx i).symm

/-! ### Three-Subsystem Block Decomposition and Target-Stage Absorber Force -/

/-- Reassembling the resonating, target, and vibrating subvectors recovers the full vector. -/
@[simp]
theorem assembleSubvecs_subvecs {α : Type*} {d : ℕ} (s : Fin d) (xVec : Fin d → α) :
    assembleSubvecs s (resonatingSubvec s xVec) (xVec s) (vibratingSubvec s xVec) = xVec := by
  ext k; rw [assembleSubvecs_def]; dsimp only
  split_ifs with hlt heq
  · rw [resonatingSubvec_apply]
  · exact congr_arg xVec (Fin.ext heq.symm)
  · rw [vibratingSubvec_apply]; exact congr_arg xVec (Fin.ext (by dsimp; omega))

/-- Extracting the resonating subvector from `assembleSubvecs` recovers `xR`. -/
@[simp]
theorem resonatingSubvec_assembleSubvecs {α : Type*} {d : ℕ} (s : Fin d)
    (xR : Fin s.val → α) (xs : α) (xV : Fin (d - 1 - s.val) → α) :
    resonatingSubvec s (assembleSubvecs s xR xs xV) = xR := by
  ext i; rw [resonatingSubvec_apply, assembleSubvecs_def]; simp [i.isLt]

/-- Evaluating `assembleSubvecs` at the target index `s` recovers `xs`. -/
@[simp]
theorem assembleSubvecs_target {α : Type*} {d : ℕ} (s : Fin d)
    (xR : Fin s.val → α) (xs : α) (xV : Fin (d - 1 - s.val) → α) :
    assembleSubvecs s xR xs xV s = xs := by
  rw [assembleSubvecs_def]; simp

/-- Extracting the vibrating subvector from `assembleSubvecs` recovers `xV`. -/
@[simp]
theorem vibratingSubvec_assembleSubvecs {α : Type*} {d : ℕ} (s : Fin d)
    (xR : Fin s.val → α) (xs : α) (xV : Fin (d - 1 - s.val) → α) :
    vibratingSubvec s (assembleSubvecs s xR xs xV) = xV := by
  ext j; rw [vibratingSubvec_apply, assembleSubvecs_def]; dsimp only
  simp only [show ¬ (s.val + 1 + j.val < s.val) by omega, ↓reduceDIte,
    show ¬ (s.val + 1 + j.val = s.val) by omega]
  exact congr_arg xV (Fin.ext (by dsimp; omega))

private def threeBlockEquiv {d : ℕ} (s : Fin d) :
    (Fin s.val ⊕ Unit) ⊕ Fin (d - 1 - s.val) ≃ Fin d where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i.val, lt_trans i.isLt s.isLt⟩
    | Sum.inl (Sum.inr _) => s
    | Sum.inr j => ⟨s.val + 1 + j.val, by omega⟩
  invFun k :=
    if hlt : k.val < s.val then Sum.inl (Sum.inl ⟨k.val, hlt⟩)
    else if heq : k.val = s.val then Sum.inl (Sum.inr ())
    else Sum.inr ⟨k.val - s.val - 1, by have := k.isLt; omega⟩
  left_inv x := by
    rcases x with ((i | ⟨⟩) | j)
    · simp [i.isLt]
    · simp
    · dsimp only
      simp only [show ¬ (s.val + 1 + j.val < s.val) by omega, ↓reduceDIte,
        show ¬ (s.val + 1 + j.val = s.val) by omega]
      exact congr_arg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv k := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact Fin.ext h2.symm
    · exact Fin.ext (by dsimp; omega)

private theorem sum_fin_split_at {M : Type*} [AddCommMonoid M] {d : ℕ}
    (s : Fin d) (f : Fin d → M) :
    (∑ k : Fin d, f k) =
      (∑ i : Fin s.val, f ⟨i.val, lt_trans i.isLt s.isLt⟩) + f s +
        (∑ j : Fin (d - 1 - s.val), f ⟨s.val + 1 + j.val, by omega⟩) := by
  rw [← Equiv.sum_comp (threeBlockEquiv s) f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [threeBlockEquiv]

private theorem dynamicStiffness_eq_zero_of_sep {d : ℕ} (P : MassSpringChain d) (ω : ℝ)
    {i j : Fin d} (hsep : i.val + 1 < j.val) :
    P.dynamicStiffness ω i j = 0 ∧ P.dynamicStiffness ω j i = 0 := by
  have h1 : P.dynamicStiffness ω i j = 0 := by
    simp only [MassSpringChain.dynamicStiffness_apply, MassSpringChain.dampingMatrix_apply,
      MassSpringChain.stiffnessMatrix_apply, chainTridiagonal_apply]
    have hne : i ≠ j := fun h ↦ by have := Fin.mk.inj h; omega
    simp [hne, show ¬ (j.val + 1 = i.val) by omega, show ¬ (i.val + 1 = j.val) by omega]
  have hsym := congr_fun (congr_fun (dynamicStiffness_isSymm P ω) i) j
  simp only [Matrix.transpose_apply] at hsym; exact ⟨h1, hsym ▸ h1⟩

/-- Resonating-block row identity `(A(ω) x⃗)_R = A_R(ω) x⃗_R + x⃗_s a_R(ω)`. -/
theorem resonatingSubvec_dynamicStiffness_mulVec {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (xVec : Fin d → ℂ) :
    resonatingSubvec s (P.dynamicStiffness ω *ᵥ xVec) =
      P.resonatingDSM s ω *ᵥ resonatingSubvec s xVec + xVec s • P.resonatingCoupling s ω := by
  ext i
  simp only [resonatingSubvec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  rw [sum_fin_split_at s]
  have hV : (∑ j : Fin (d - 1 - s.val),
      P.dynamicStiffness ω ⟨i.val, lt_trans i.isLt s.isLt⟩ ⟨s.val + 1 + j.val, by omega⟩ *
        xVec ⟨s.val + 1 + j.val, by omega⟩) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [(dynamicStiffness_eq_zero_of_sep P ω (i := ⟨i.val, lt_trans i.isLt s.isLt⟩)
      (j := ⟨s.val + 1 + j.val, by omega⟩) (by dsimp; omega)).1, zero_mul]
  rw [hV, add_zero]
  simp only [MassSpringChain.resonatingDSM_apply, MassSpringChain.resonatingCoupling_apply]; ring

/-- Target-row identity `(A(ω) x⃗)_s = a_R(ω)ᵀ x⃗_R + a_{s,s}(ω) x⃗_s + a_V(ω)ᵀ x⃗_V`. -/
theorem target_dynamicStiffness_mulVec {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (xVec : Fin d → ℂ) :
    (P.dynamicStiffness ω *ᵥ xVec) s =
      dotProduct (P.resonatingCoupling s ω) (resonatingSubvec s xVec) +
        P.targetDiagEntry s ω * xVec s +
        dotProduct (P.vibratingCoupling s ω) (vibratingSubvec s xVec) := by
  simp only [Matrix.mulVec, dotProduct]; rw [sum_fin_split_at s]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym := congr_fun (congr_fun (dynamicStiffness_isSymm P ω) s)
        ⟨i.val, lt_trans i.isLt s.isLt⟩
      simp only [Matrix.transpose_apply] at hsym
      rw [← hsym, MassSpringChain.resonatingCoupling_apply, resonatingSubvec_apply]
    · rw [MassSpringChain.targetDiagEntry_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym := congr_fun (congr_fun (dynamicStiffness_isSymm P ω) s)
      ⟨s.val + 1 + j.val, by omega⟩
    simp only [Matrix.transpose_apply] at hsym
    rw [← hsym, MassSpringChain.vibratingCoupling_apply, vibratingSubvec_apply]

/-- Vibrating-block row identity `(A(ω) x⃗)_V = x⃗_s a_V(ω) + A_V(ω) x⃗_V`. -/
theorem vibratingSubvec_dynamicStiffness_mulVec {d : ℕ}
    (P : MassSpringChain d) (s : Fin d) (ω : ℝ) (xVec : Fin d → ℂ) :
    vibratingSubvec s (P.dynamicStiffness ω *ᵥ xVec) =
      xVec s • P.vibratingCoupling s ω + P.vibratingDSM s ω *ᵥ vibratingSubvec s xVec := by
  ext j
  simp only [vibratingSubvec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  rw [sum_fin_split_at s]
  have hR : (∑ i : Fin s.val,
      P.dynamicStiffness ω ⟨s.val + 1 + j.val, by omega⟩ ⟨i.val, lt_trans i.isLt s.isLt⟩ *
        xVec ⟨i.val, lt_trans i.isLt s.isLt⟩) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [(dynamicStiffness_eq_zero_of_sep P ω (i := ⟨i.val, lt_trans i.isLt s.isLt⟩)
      (j := ⟨s.val + 1 + j.val, by omega⟩) (by dsimp; omega)).2, zero_mul]
  rw [hR, zero_add]
  simp only [MassSpringChain.vibratingCoupling_apply, MassSpringChain.vibratingDSM_apply]; ring

private theorem eq_iff_subvecs_eq {α : Type*} {d : ℕ} (s : Fin d) (u v : Fin d → α) :
    u = v ↔ resonatingSubvec s u = resonatingSubvec s v ∧ u s = v s ∧
      vibratingSubvec s u = vibratingSubvec s v := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨hR, hs, hV⟩ ↦ ?_⟩
  rw [← assembleSubvecs_subvecs s u, ← assembleSubvecs_subvecs s v, hR, hs, hV]

private theorem resonatingSubvec_rhs {d : ℕ} (p s : Fin d) (fdVec faVec : ℂ) :
    resonatingSubvec s (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p) =
      faVec • resonatingInput ℂ p s := by
  ext i
  simp only [resonatingSubvec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    disturbanceInput_apply, absorberInput_apply, resonatingInput_apply]
  have hd : i.val + 1 ≠ d := by have := i.isLt; have := s.isLt; omega
  have hp_eq : (⟨i.val, lt_trans i.isLt s.isLt⟩ : Fin d) = p ↔ i.val = p.val :=
    ⟨fun h ↦ Fin.mk.inj h, fun h ↦ Fin.ext h⟩
  simp [hd, hp_eq]

/-- Three-block decomposition of `IsPhasorBalance` in the interior non-collocated case
`p < s` and `s.val + 1 < d`. -/
theorem isPhasorBalance_normal_iff {d : ℕ} (P : MassSpringChain d) {p s : Fin d}
    (hp : p < s) (hs : s.val + 1 < d) (ω : ℝ) (fdVec faVec : ℂ) (xVec : Fin d → ℂ) :
    IsPhasorBalance P p ω fdVec faVec xVec ↔
      P.resonatingDSM s ω *ᵥ resonatingSubvec s xVec + xVec s • P.resonatingCoupling s ω =
          faVec • resonatingInput ℂ p s ∧
        dotProduct (P.resonatingCoupling s ω) (resonatingSubvec s xVec) +
            P.targetDiagEntry s ω * xVec s +
            dotProduct (P.vibratingCoupling s ω) (vibratingSubvec s xVec) = 0 ∧
        xVec s • P.vibratingCoupling s ω + P.vibratingDSM s ω *ᵥ vibratingSubvec s xVec =
          fdVec • vibratingInput ℂ d s := by
  rw [isPhasorBalance_iff, eq_iff_subvecs_eq s, resonatingSubvec_dynamicStiffness_mulVec,
    target_dynamicStiffness_mulVec, vibratingSubvec_dynamicStiffness_mulVec, resonatingSubvec_rhs]
  have hrs : (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p) s = 0 := by
    simp [disturbanceInput_apply, absorberInput_apply, Nat.ne_of_lt hs, ne_of_gt hp]
  have hrV : vibratingSubvec s (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p) =
      fdVec • vibratingInput ℂ d s := by
    ext j
    simp only [vibratingSubvec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      disturbanceInput_apply, absorberInput_apply, vibratingInput_apply]
    have hd : s.val + 1 + j.val + 1 = d ↔ j.val + 1 = d - 1 - s.val := by omega
    have hps : (⟨s.val + 1 + j.val, by omega⟩ : Fin d) ≠ p :=
      fun h ↦ by have := Fin.mk.inj h; have : p.val < s.val := hp; omega
    simp [hd, hps]
  rw [hrs, hrV]

/-- Two-block degenerate decomposition of `IsPhasorBalance` in the marginal case `p < s` and
`s.val + 1 = d` where the disturbance acts directly on the target mass `m_s`. -/
theorem isPhasorBalance_marginal_iff {d : ℕ} (P : MassSpringChain d) {p s : Fin d}
    (hp : p < s) (hs : s.val + 1 = d) (ω : ℝ) (fdVec faVec : ℂ) (xVec : Fin d → ℂ) :
    IsPhasorBalance P p ω fdVec faVec xVec ↔
      P.resonatingDSM s ω *ᵥ resonatingSubvec s xVec + xVec s • P.resonatingCoupling s ω =
          faVec • resonatingInput ℂ p s ∧
        P.targetDiagEntry s ω * xVec s +
            dotProduct (P.resonatingCoupling s ω) (resonatingSubvec s xVec) = fdVec := by
  rw [isPhasorBalance_iff, eq_iff_subvecs_eq s, resonatingSubvec_dynamicStiffness_mulVec,
    target_dynamicStiffness_mulVec, vibratingSubvec_dynamicStiffness_mulVec, resonatingSubvec_rhs]
  have hrs : (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p) s = fdVec := by
    simp [disturbanceInput_apply, absorberInput_apply, hs, ne_of_gt hp]
  have hV_empty : ∀ j : Fin (d - 1 - s.val), False := fun j ↦ by have := j.isLt; omega
  have hdotV : dotProduct (P.vibratingCoupling s ω) (vibratingSubvec s xVec) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ False.elim (hV_empty j)
  have hsubV : xVec s • P.vibratingCoupling s ω + P.vibratingDSM s ω *ᵥ vibratingSubvec s xVec =
      vibratingSubvec s (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p) := by
    ext j; exact False.elim (hV_empty j)
  rw [hrs, hdotV, add_zero]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, by linear_combination h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by linear_combination h2, hsubV⟩⟩

/-- Target-stage absorber link force and solved subsystem displacements when `x⃗_s = 0` in the
normal case `p < s` and `s.val + 1 < d`, under invertibility of `A_R(ω)` and `A_V(ω)` and nonzero
resonating transfer scalar. -/
theorem stopped_subvecs_and_force_normal_of_isUnit {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (hs : s.val + 1 < d) {ω : ℝ} {fdVec faVec : ℂ}
    {xVec : Fin d → ℂ} (hBal : IsPhasorBalance P p ω fdVec faVec xVec)
    (hAR : IsUnit (P.resonatingDSM s ω)) (hAV : IsUnit (P.vibratingDSM s ω))
    (hTrans : P.resonatingTransfer p s ω ≠ 0) (hx : xVec s = 0) :
    faVec = stoppedAbsorberForceNormal P p s ω fdVec ∧
      resonatingSubvec s xVec = (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) ∧
      vibratingSubvec s xVec = (P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s) := by
  rcases (isPhasorBalance_normal_iff P hp hs ω fdVec faVec xVec).mp hBal with ⟨hR, hmid, hV⟩
  rw [hx, zero_smul, add_zero] at hR; rw [hx, zero_smul, zero_add] at hV
  have hxR : resonatingSubvec s xVec =
      (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) := by
    have := nonsing_inv_mulVec hAR (resonatingSubvec s xVec); rw [hR] at this; exact this.symm
  have hxV : vibratingSubvec s xVec =
      (P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s) := by
    have := nonsing_inv_mulVec hAV (vibratingSubvec s xVec); rw [hV] at this; exact this.symm
  rw [hxR, hxV, hx, mul_zero, add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← MassSpringChain.resonatingTransfer_def, ← MassSpringChain.vibratingTransfer_def] at hmid
  refine ⟨?_, hxR, hxV⟩
  rw [stoppedAbsorberForceNormal_def]; apply mul_right_cancel₀ hTrans
  have hinv := inv_mul_cancel₀ hTrans
  linear_combination hmid + P.vibratingTransfer s ω * fdVec * hinv

/-- Target-stage absorber link force and solved resonating displacement when `x⃗_s = 0` in the
marginal case `p < s` and `s.val + 1 = d`, under invertibility of `A_R(ω)` and nonzero resonating
transfer scalar. -/
theorem stopped_subvecs_and_force_marginal_of_isUnit {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (hs : s.val + 1 = d) {ω : ℝ} {fdVec faVec : ℂ}
    {xVec : Fin d → ℂ} (hBal : IsPhasorBalance P p ω fdVec faVec xVec)
    (hAR : IsUnit (P.resonatingDSM s ω))
    (hTrans : P.resonatingTransfer p s ω ≠ 0) (hx : xVec s = 0) :
    faVec = stoppedAbsorberForceMarginal P p s ω fdVec ∧
      resonatingSubvec s xVec = (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) := by
  rcases (isPhasorBalance_marginal_iff P hp hs ω fdVec faVec xVec).mp hBal with ⟨hR, hmid⟩
  rw [hx, zero_smul, add_zero] at hR
  have hxR : resonatingSubvec s xVec =
      (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) := by
    have := nonsing_inv_mulVec hAR (resonatingSubvec s xVec); rw [hR] at this; exact this.symm
  rw [hxR, hx, mul_zero, zero_add, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    ← MassSpringChain.resonatingTransfer_def] at hmid
  exact ⟨by rw [stoppedAbsorberForceMarginal_def, ← hmid, mul_comm faVec,
    inv_mul_cancel_left₀ hTrans], hxR⟩

/-- Full target-stage characterization (`x⃗_s = 0 ↔ f⃗_a = ...`) in the normal case `p < s` and
`s.val + 1 < d` under invertibility of `A(ω)`, `A_R(ω)`, `A_V(ω)` and nonzero transfer. -/
theorem total_absorber_force_normal_of_isUnit {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (hs : s.val + 1 < d) {ω : ℝ} {fdVec faVec : ℂ}
    {xVec : Fin d → ℂ} (hBal : IsPhasorBalance P p ω fdVec faVec xVec)
    (hA : IsUnit (P.dynamicStiffness ω)) (hAR : IsUnit (P.resonatingDSM s ω))
    (hAV : IsUnit (P.vibratingDSM s ω)) (hTrans : P.resonatingTransfer p s ω ≠ 0) :
    (xVec s = 0 ↔ faVec = stoppedAbsorberForceNormal P p s ω fdVec) ∧
      (xVec s = 0 →
        resonatingSubvec s xVec = (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) ∧
        vibratingSubvec s xVec = (P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s)) := by
  refine ⟨⟨fun hx ↦ (stopped_subvecs_and_force_normal_of_isUnit P hp hs hBal hAR hAV hTrans hx).1,
    fun hfa ↦ ?_⟩,
    fun hx ↦ (stopped_subvecs_and_force_normal_of_isUnit P hp hs hBal hAR hAV hTrans hx).2⟩
  let x₀ := assembleSubvecs s ((P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s)) 0
    ((P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s))
  have hBal₀ : IsPhasorBalance P p ω fdVec faVec x₀ := by
    rw [isPhasorBalance_normal_iff P hp hs]
    simp only [x₀, resonatingSubvec_assembleSubvecs, assembleSubvecs_target,
      vibratingSubvec_assembleSubvecs, zero_smul, add_zero, zero_add, mul_zero]
    refine ⟨mulVec_nonsing_inv hAR _, ?_, mulVec_nonsing_inv hAV _⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← MassSpringChain.resonatingTransfer_def,
      ← MassSpringChain.vibratingTransfer_def, hfa, stoppedAbsorberForceNormal_def]
    have hinv := inv_mul_cancel₀ hTrans
    linear_combination -P.vibratingTransfer s ω * fdVec * hinv
  rw [isPhasorBalance_iff] at hBal hBal₀
  have h1 := nonsing_inv_mulVec hA xVec; have h2 := nonsing_inv_mulVec hA x₀
  rw [hBal] at h1; rw [hBal₀] at h2; rw [h1.symm.trans h2]; exact assembleSubvecs_target _ _ _ _

/-- Full target-stage characterization (`x⃗_s = 0 ↔ f⃗_a = ...`) in the marginal case `p < s` and
`s.val + 1 = d` under invertibility of `A(ω)` and `A_R(ω)` and nonzero transfer. -/
theorem total_absorber_force_marginal_of_isUnit {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (hs : s.val + 1 = d) {ω : ℝ} {fdVec faVec : ℂ}
    {xVec : Fin d → ℂ} (hBal : IsPhasorBalance P p ω fdVec faVec xVec)
    (hA : IsUnit (P.dynamicStiffness ω)) (hAR : IsUnit (P.resonatingDSM s ω))
    (hTrans : P.resonatingTransfer p s ω ≠ 0) :
    (xVec s = 0 ↔ faVec = stoppedAbsorberForceMarginal P p s ω fdVec) ∧
      (xVec s = 0 →
        resonatingSubvec s xVec =
          (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s)) := by
  refine ⟨⟨fun hx ↦ (stopped_subvecs_and_force_marginal_of_isUnit P hp hs hBal hAR hTrans hx).1,
    fun hfa ↦ ?_⟩,
    fun hx ↦ (stopped_subvecs_and_force_marginal_of_isUnit P hp hs hBal hAR hTrans hx).2⟩
  let x₀ := assembleSubvecs s ((P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s)) 0 0
  have hBal₀ : IsPhasorBalance P p ω fdVec faVec x₀ := by
    rw [isPhasorBalance_marginal_iff P hp hs]
    simp only [x₀, resonatingSubvec_assembleSubvecs, assembleSubvecs_target,
      zero_smul, add_zero, mul_zero, zero_add]
    refine ⟨mulVec_nonsing_inv hAR _, ?_⟩
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      ← MassSpringChain.resonatingTransfer_def, hfa, stoppedAbsorberForceMarginal_def]
    calc (P.resonatingTransfer p s ω)⁻¹ * fdVec * P.resonatingTransfer p s ω
        = ((P.resonatingTransfer p s ω)⁻¹ * P.resonatingTransfer p s ω) * fdVec := by ring
      _ = fdVec := by rw [inv_mul_cancel₀ hTrans, one_mul]
  rw [isPhasorBalance_iff] at hBal hBal₀
  have h1 := nonsing_inv_mulVec hA xVec; have h2 := nonsing_inv_mulVec hA x₀
  rw [hBal] at h1; rw [hBal₀] at h2; rw [h1.symm.trans h2]; exact assembleSubvecs_target _ _ _ _

/-- Positive-damping target-stage absorber force theorem in the normal case `p < s` and
`s.val + 1 < d`, discharging all invertibility and coupling conditions automatically. -/
theorem total_absorber_force_normal {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (hs : s.val + 1 < d) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) :
    (xVec s = 0 ↔ faVec = stoppedAbsorberForceNormal P p s ω fdVec) ∧
      (xVec s = 0 →
        resonatingSubvec s xVec = (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) ∧
        vibratingSubvec s xVec = (P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s)) :=
  total_absorber_force_normal_of_isUnit P hp hs hBal
    (dynamicStiffness_isUnit_of_pos_damping P hω hc)
    (resonatingDSM_isUnit_of_pos_damping P s hω hc)
    (vibratingDSM_isUnit_of_pos_damping P s hω hc)
    (resonatingTransfer_ne_zero_of_pos_damping P hp hω hc)

/-- Positive-damping target-stage absorber force theorem in the marginal case `p < s` and
`s.val + 1 = d`, discharging all invertibility and coupling conditions automatically. -/
theorem total_absorber_force_marginal {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) (hs : s.val + 1 = d) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) :
    (xVec s = 0 ↔ faVec = stoppedAbsorberForceMarginal P p s ω fdVec) ∧
      (xVec s = 0 →
        resonatingSubvec s xVec =
          (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s)) :=
  total_absorber_force_marginal_of_isUnit P hp hs hBal
    (dynamicStiffness_isUnit_of_pos_damping P hω hc)
    (resonatingDSM_isUnit_of_pos_damping P s hω hc)
    (resonatingTransfer_ne_zero_of_pos_damping P hp hω hc)

/-- Unified positive-damping target-stage absorber force theorem covering all `p < s ≤ d - 1`. -/
theorem total_absorber_force {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) :
    (xVec s = 0 ↔ faVec = stoppedAbsorberForce P p s ω fdVec) ∧
      (xVec s = 0 →
        resonatingSubvec s xVec = (P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s) ∧
        vibratingSubvec s xVec = (P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s)) := by
  rw [stoppedAbsorberForce_def]
  by_cases hs : s.val + 1 < d
  · simp only [hs, ↓reduceIte]; exact total_absorber_force_normal P hp hs hω hc hBal
  · have hm := total_absorber_force_marginal P hp (by omega) hω hc hBal
    simp only [hs, ↓reduceIte]; refine ⟨hm.1, fun hx ↦ ⟨hm.2 hx, ?_⟩⟩
    ext j; have := j.isLt; omega

/-- Undamped three-mass witness (`d = 3, p = 1, s = 2` in 0-based indexing) with strictly positive
masses and spring stiffnesses for which `A_R(ω)` is invertible and `a_{s,s}(ω) ≠ 0`, yet the
resonating transfer scalar `a_R(ω)ᵀ A_R(ω)⁻¹ D_a` vanishes due to an upstream local resonance. -/
theorem undamped_resonatingTransfer_eq_zero_witness :
    ∃ P : MassSpringChain 3,
      let p : Fin 3 := ⟨1, by omega⟩
      let s : Fin 3 := ⟨2, by omega⟩
      (∀ i : Fin 3, 0 < P.mass i) ∧ (∀ ℓ : Fin 4, 0 < P.stiffness ℓ) ∧ P.damping = 0 ∧
        IsUnit (P.resonatingDSM s 1) ∧ P.targetDiagEntry s 1 ≠ 0 ∧
        P.resonatingTransfer p s 1 = 0 := by
  let P : MassSpringChain 3 := { mass := ![2, 1, 1], damping := 0, stiffness := fun _ ↦ 1 }
  let p : Fin 3 := ⟨1, by omega⟩
  let s : Fin 3 := ⟨2, by omega⟩
  have hAR : IsUnit (P.resonatingDSM s 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [P, s, MassSpringChain.resonatingDSM_apply, MassSpringChain.dynamicStiffness_apply,
      MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
      chainTridiagonal_apply]
    norm_num
  refine ⟨P, fun i ↦ by fin_cases i <;> norm_num [P], fun _ ↦ by norm_num [P], rfl, hAR, ?_, ?_⟩
  · have hdiag : P.targetDiagEntry s 1 = 1 := by
      simp [P, s, MassSpringChain.targetDiagEntry_apply, MassSpringChain.dynamicStiffness_apply,
        MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
        chainTridiagonal_apply]
    rw [hdiag]; exact one_ne_zero
  · let u : Fin 2 → ℂ := ![-1, 0]
    have hu : P.resonatingDSM s 1 *ᵥ u = resonatingInput ℂ p s := by
      ext i; fin_cases i
      · simp [P, p, s, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          MassSpringChain.resonatingDSM_apply, MassSpringChain.dynamicStiffness_apply,
          MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
          chainTridiagonal_apply, resonatingInput_apply]; norm_num
      · simp [P, p, s, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          MassSpringChain.resonatingDSM_apply, MassSpringChain.dynamicStiffness_apply,
          MassSpringChain.dampingMatrix_apply, MassSpringChain.stiffnessMatrix_apply,
          chainTridiagonal_apply, resonatingInput_apply]
    have hu_inv : (P.resonatingDSM s 1)⁻¹ *ᵥ resonatingInput ℂ p s = u := by
      have := nonsing_inv_mulVec hAR u; rw [hu] at this; exact this
    change P.resonatingTransfer p s 1 = 0
    rw [MassSpringChain.resonatingTransfer_def, hu_inv]
    simp [P, s, u, dotProduct, Fin.sum_univ_two]

/-! ### Link Elastic Potential Energies, Target-Stage Formulas, and Structural Invariance -/

private theorem linkExtension_harmonicSignal {d : ℕ} (xVec : Fin d → ℂ) (ω t : ℝ)
    (ℓ : Fin (d + 1)) :
    linkExtension (fun i ↦ harmonicSignal (xVec i) ω t) ℓ =
      harmonicSignal (linkExtension xVec ℓ) ω t := by
  rw [linkExtension_def, linkExtension_def, harmonicSignal_sub]
  congr 1 <;> split_ifs <;> simp

private theorem complex_re_sq (w : ℂ) : w.re ^ 2 = (1 / 2 : ℝ) * (‖w‖ ^ 2 + (w ^ 2).re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq w, Complex.mul_re]; ring

/-- Steady-state link elastic potential energy decomposes into its time-average `W̄_{ℓ,mean}` plus
a double-frequency harmonic component generated by `W⃗_ℓ`. -/
theorem linkElasticEnergy_eq_mean_add_harmonic {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ω : ℝ) (ℓ : Fin (d + 1)) (t : ℝ) :
    linkElasticEnergy P (fun τ i ↦ harmonicSignal (xVec i) ω τ) ℓ t =
      linkEnergyMean P xVec ℓ + harmonicSignal (linkEnergyPhasor P xVec ℓ) (2 * ω) t := by
  rw [linkElasticEnergy_def, linkExtension_harmonicSignal, linkEnergyMean_def,
    linkEnergyPhasor_def, harmonicSignal_apply, harmonicSignal_apply]
  set z : ℂ := linkExtension xVec ℓ
  set e : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have he_norm : ‖e‖ = 1 := by
    have harg : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simpa [e, harg] using Complex.norm_exp_ofReal_mul_I (ω * t)
  have he_sq : e ^ 2 = Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (t : ℂ)) := by
    dsimp only [e]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hmul : ((1 / 4 : ℝ) * P.stiffness ℓ : ℂ) * z ^ 2 *
      Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (t : ℂ)) =
      (((1 / 4 : ℝ) * P.stiffness ℓ : ℝ) : ℂ) * (z * e) ^ 2 := by
    rw [mul_pow, he_sq]; push_cast; ring
  rw [complex_re_sq (z * e), norm_mul, he_norm, mul_one, hmul, Complex.re_ofReal_mul]; ring

/-- For nonnegative spring stiffness `0 ≤ k_ℓ`, the sum of the mean link energy and oscillating
phasor amplitude equals `linkEnergyMax`. -/
theorem linkEnergyMean_add_norm_phasor_eq_max {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) {ℓ : Fin (d + 1)} (hk : 0 ≤ P.stiffness ℓ) :
    linkEnergyMean P xVec ℓ + ‖linkEnergyPhasor P xVec ℓ‖ = linkEnergyMax P xVec ℓ := by
  rw [linkEnergyMean_def, linkEnergyPhasor_def, linkEnergyMax_def]
  have hcast : ((1 / 4 : ℝ) * P.stiffness ℓ : ℂ) = (((1 / 4 : ℝ) * P.stiffness ℓ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]; ring

/-- Pointwise upper bound `W_ℓ(t) ≤ W_{ℓ,max}` for all `t : ℝ` when `0 ≤ k_ℓ`. -/
theorem linkElasticEnergy_le_max {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ω : ℝ) {ℓ : Fin (d + 1)}
    (hk : 0 ≤ P.stiffness ℓ) (t : ℝ) :
    linkElasticEnergy P (fun τ i ↦ harmonicSignal (xVec i) ω τ) ℓ t ≤
      linkEnergyMax P xVec ℓ := by
  rw [linkElasticEnergy_def, linkExtension_harmonicSignal, linkEnergyMax_def, harmonicSignal_apply]
  have habs : |(linkExtension xVec ℓ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re| ≤
      ‖linkExtension xVec ℓ‖ := by
    have harg : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    calc |(linkExtension xVec ℓ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re|
        ≤ ‖linkExtension xVec ℓ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖linkExtension xVec ℓ‖ * ‖Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)‖ := by
          rw [norm_mul, harg]
      _ = ‖linkExtension xVec ℓ‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_left
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2) (by positivity)

/-- Boundedness above of the time-domain trajectory range of `linkElasticEnergy` when `0 ≤ k_ℓ`. -/
theorem bddAbove_range_linkElasticEnergy {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) (ω : ℝ) {ℓ : Fin (d + 1)}
    (hk : 0 ≤ P.stiffness ℓ) :
    BddAbove (Set.range (linkElasticEnergy P (fun τ i ↦ harmonicSignal (xVec i) ω τ) ℓ)) :=
  ⟨linkEnergyMax P xVec ℓ, by rintro _ ⟨t, rfl⟩; exact linkElasticEnergy_le_max P xVec ω hk t⟩

/-- For `ω ≠ 0`, `linkEnergyMax` is attained at an explicit time instant `t`. -/
theorem exists_linkElasticEnergy_eq_max {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) {ω : ℝ} (hω : ω ≠ 0) (ℓ : Fin (d + 1)) :
    ∃ t : ℝ,
      linkElasticEnergy P (fun τ i ↦ harmonicSignal (xVec i) ω τ) ℓ t =
        linkEnergyMax P xVec ℓ := by
  set z : ℂ := linkExtension xVec ℓ
  refine ⟨-Complex.arg z / ω, ?_⟩
  rw [linkElasticEnergy_def, linkExtension_harmonicSignal, linkEnergyMax_def, harmonicSignal_apply]
  have harg : Complex.I * (ω : ℂ) * ((-Complex.arg z / ω : ℝ) : ℂ) =
      -((Complex.arg z : ℂ) * Complex.I) := by
    have hreal : ω * (-Complex.arg z / ω) = -Complex.arg z := by field_simp
    calc Complex.I * (ω : ℂ) * ((-Complex.arg z / ω : ℝ) : ℂ)
        = ((ω * (-Complex.arg z / ω) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = -((Complex.arg z : ℂ) * Complex.I) := by rw [hreal]; push_cast; ring
  have hprod : z * Complex.exp (Complex.I * (ω : ℂ) * ((-Complex.arg z / ω : ℝ) : ℂ)) =
      (‖z‖ : ℂ) := by
    rw [harg]
    calc z * Complex.exp (-((Complex.arg z : ℂ) * Complex.I))
        = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
            Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I +
            -((Complex.arg z : ℂ) * Complex.I)) := by rw [mul_assoc, ← Complex.exp_add]
      _ = (‖z‖ : ℂ) := by simp
  change (1 / 2 : ℝ) * P.stiffness ℓ *
      (z * Complex.exp (Complex.I * (ω : ℂ) * ((-Complex.arg z / ω : ℝ) : ℂ))).re ^ 2 =
    (1 / 2 : ℝ) * P.stiffness ℓ * ‖z‖ ^ 2
  rw [hprod, Complex.ofReal_re]

/-- For `0 ≤ k_ℓ` and `ω ≠ 0`, the time supremum `sSup` of `linkElasticEnergy` equals
`linkEnergyMax`. -/
theorem sSup_linkElasticEnergy_eq_max {d : ℕ}
    (P : MassSpringChain d) (xVec : Fin d → ℂ) {ω : ℝ} (hω : ω ≠ 0) {ℓ : Fin (d + 1)}
    (hk : 0 ≤ P.stiffness ℓ) :
    sSup (Set.range (linkElasticEnergy P (fun τ i ↦ harmonicSignal (xVec i) ω τ) ℓ)) =
      linkEnergyMax P xVec ℓ := by
  rcases exists_linkElasticEnergy_eq_max P xVec hω ℓ with ⟨t₀, ht₀⟩
  refine le_antisymm (csSup_le ⟨_, ⟨t₀, rfl⟩⟩
    (by rintro _ ⟨t, rfl⟩; exact linkElasticEnergy_le_max P xVec ω hk t)) ?_
  rw [← ht₀]; exact le_csSup (bddAbove_range_linkElasticEnergy P xVec ω hk) ⟨t₀, rfl⟩

private theorem dotProduct_eq_single_of_apply {m : ℕ} (e v : Fin m → ℂ) {i₀ : Fin m}
    (h1 : e i₀ = 1) (h0 : ∀ i, i ≠ i₀ → e i = 0) : dotProduct e v = v i₀ := by
  rw [dotProduct, Finset.sum_eq_single i₀]
  · simp [h1]
  · intro i _ hi; simp [h0 i hi]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private theorem dotProduct_eq_zero_of_apply {m : ℕ} (e v : Fin m → ℂ)
    (h0 : ∀ i, e i = 0) : dotProduct e v = 0 := by
  rw [dotProduct]; exact Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]

/-- Representation of `linkExtension xVec ℓ` via the extended standard basis vectors `e_m`. -/
theorem linkExtension_eq_dotProduct_extendedBasis {d : ℕ}
    (xVec : Fin d → ℂ) (ℓ : Fin (d + 1)) :
    linkExtension xVec ℓ =
      dotProduct (extendedBasis ℂ d (ℓ.val + 1) - extendedBasis ℂ d ℓ.val) xVec := by
  rw [sub_dotProduct, linkExtension_def]; congr 1
  · by_cases h : ℓ.val < d
    · simp only [h, ↓reduceDIte]
      exact (dotProduct_eq_single_of_apply _ xVec (i₀ := ⟨ℓ.val, h⟩) (by simp)
        (fun i hi ↦ by simp [show i.val ≠ ℓ.val from fun heq ↦ hi (Fin.ext heq)])).symm
    · simp only [h, ↓reduceDIte]
      exact (dotProduct_eq_zero_of_apply _ xVec
        (fun i ↦ by simp [show i.val ≠ ℓ.val by omega])).symm
  · by_cases h : 0 < ℓ.val
    · simp only [h, ↓reduceDIte]
      exact (dotProduct_eq_single_of_apply _ xVec (i₀ := ⟨ℓ.val - 1, by omega⟩)
        (by simp [show ℓ.val - 1 + 1 = ℓ.val by omega])
        (fun i hi ↦ by
          simp [show i.val + 1 ≠ ℓ.val from fun heq ↦ hi (Fin.ext (by dsimp; omega))])).symm
    · simp only [h, ↓reduceDIte]
      exact (dotProduct_eq_zero_of_apply _ xVec
        (fun i ↦ by simp [show i.val + 1 ≠ ℓ.val by omega])).symm

/-- General receptance-matrix form of `linkEnergyMax` under `IsPhasorBalance` and invertible
`A(ω)`. -/
theorem linkEnergyMax_eq_extendedBasis {d : ℕ}
    (P : MassSpringChain d) (p : Fin d) (ω : ℝ) (fdVec faVec : ℂ) (xVec : Fin d → ℂ)
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec)
    (hUnit : IsUnit (P.dynamicStiffness ω)) (ℓ : Fin (d + 1)) :
    linkEnergyMax P xVec ℓ =
      (1 / 2 : ℝ) * P.stiffness ℓ *
        ‖dotProduct (extendedBasis ℂ d (ℓ.val + 1) - extendedBasis ℂ d ℓ.val)
          ((P.dynamicStiffness ω)⁻¹ *ᵥ
            (fdVec • disturbanceInput ℂ d + faVec • absorberInput ℂ p))‖ ^ 2 := by
  rw [linkEnergyMax_def, linkExtension_eq_dotProduct_extendedBasis]
  rw [isPhasorBalance_iff] at hBal
  have hx := nonsing_inv_mulVec hUnit xVec; rw [hBal] at hx; rw [hx]

/-- When `x⃗_s = 0`, any link `ℓ` in the resonating subsystem (`ℓ.val ≤ s.val`) has relative
displacement given by `(e_{r,ℓ+1} - e_{r,ℓ})ᵀ x⃗_R`. -/
theorem linkExtension_stopped_resonating {d : ℕ} {s : Fin d} {xVec : Fin d → ℂ}
    (hx : xVec s = 0) {ℓ : Fin (d + 1)} (hℓ : ℓ.val ≤ s.val) :
    linkExtension xVec ℓ =
      dotProduct (resonatingExtendedBasis ℂ s (ℓ.val + 1) -
        resonatingExtendedBasis ℂ s ℓ.val) (resonatingSubvec s xVec) := by
  rw [sub_dotProduct, linkExtension_def]; congr 1
  · have hlt_d : ℓ.val < d := lt_of_le_of_lt hℓ s.isLt
    simp only [hlt_d, ↓reduceDIte]
    by_cases hlt_s : ℓ.val < s.val
    · rw [dotProduct_eq_single_of_apply _ _ (i₀ := ⟨ℓ.val, hlt_s⟩) (by simp)
        (fun i hi ↦ by simp [show i.val ≠ ℓ.val from fun heq ↦ hi (Fin.ext heq)]),
        resonatingSubvec_apply]
    · rw [show (⟨ℓ.val, hlt_d⟩ : Fin d) = s from Fin.ext (by dsimp; omega), hx]
      exact (dotProduct_eq_zero_of_apply _ _
        (fun i ↦ by simp [show i.val ≠ ℓ.val by omega])).symm
  · by_cases hpos : 0 < ℓ.val
    · simp only [hpos, ↓reduceDIte]
      rw [dotProduct_eq_single_of_apply _ _ (i₀ := ⟨ℓ.val - 1, by omega⟩)
        (by simp [show ℓ.val - 1 + 1 = ℓ.val by omega])
        (fun i hi ↦ by
          simp [show i.val + 1 ≠ ℓ.val from fun heq ↦ hi (Fin.ext (by dsimp; omega))]),
        resonatingSubvec_apply]
    · simp only [hpos, ↓reduceDIte]
      exact (dotProduct_eq_zero_of_apply _ _
        (fun i ↦ by simp [show i.val + 1 ≠ ℓ.val by omega])).symm

/-- When `x⃗_s = 0`, any link `ℓ` in the vibrating subsystem (`s.val < ℓ.val`) has relative
displacement given by `(e_{v,ℓ+1} - e_{v,ℓ})ᵀ x⃗_V` (including in the marginal case `s.val + 1 = d`
where both sides vanish). -/
theorem linkExtension_stopped_vibrating {d : ℕ} {s : Fin d} {xVec : Fin d → ℂ}
    (hx : xVec s = 0) {ℓ : Fin (d + 1)} (hℓ : s.val < ℓ.val) :
    linkExtension xVec ℓ =
      dotProduct (vibratingExtendedBasis ℂ s (ℓ.val + 1) -
        vibratingExtendedBasis ℂ s ℓ.val) (vibratingSubvec s xVec) := by
  rw [sub_dotProduct, linkExtension_def]; congr 1
  · by_cases hlt_d : ℓ.val < d
    · simp only [hlt_d, ↓reduceDIte]
      rw [dotProduct_eq_single_of_apply _ _ (i₀ := ⟨ℓ.val - s.val - 1, by omega⟩)
        (by simp [show s.val + 2 + (ℓ.val - s.val - 1) = ℓ.val + 1 by omega])
        (fun j hj ↦ by
          simp [show s.val + 2 + j.val ≠ ℓ.val + 1 from fun heq ↦ hj (Fin.ext (by dsimp; omega))]),
        vibratingSubvec_apply]
      exact congr_arg xVec (Fin.ext (by dsimp; omega))
    · simp only [hlt_d, ↓reduceDIte]
      exact (dotProduct_eq_zero_of_apply _ _
        (fun j ↦ by simp [show s.val + 2 + j.val ≠ ℓ.val + 1 by omega])).symm
  · simp only [show 0 < ℓ.val by omega, ↓reduceDIte]
    by_cases heq_s1 : ℓ.val = s.val + 1
    · rw [show (⟨ℓ.val - 1, by omega⟩ : Fin d) = s from Fin.ext (by dsimp; omega), hx]
      exact (dotProduct_eq_zero_of_apply _ _
        (fun j ↦ by simp [show s.val + 2 + j.val ≠ ℓ.val by omega])).symm
    · rw [dotProduct_eq_single_of_apply _ _ (i₀ := ⟨ℓ.val - s.val - 2, by omega⟩)
        (by simp [show s.val + 2 + (ℓ.val - s.val - 2) = ℓ.val by omega])
        (fun j hj ↦ by
          simp [show s.val + 2 + j.val ≠ ℓ.val from fun heq ↦ hj (Fin.ext (by dsimp; omega))]),
        vibratingSubvec_apply]
      exact congr_arg xVec (Fin.ext (by dsimp; omega))

/-- Target-stage maximal elastic potential energy formula for links in the resonating subsystem
(`ℓ.val ≤ s.val`) under invertibility of `A_R(ω)`. -/
theorem linkEnergyMax_stopped_resonating_of_isUnit {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) (hx : xVec s = 0)
    (hAR : IsUnit (P.resonatingDSM s ω)) {ℓ : Fin (d + 1)} (hℓ : ℓ.val ≤ s.val) :
    linkEnergyMax P xVec ℓ =
      (1 / 2 : ℝ) * P.stiffness ℓ *
        ‖dotProduct (resonatingExtendedBasis ℂ s (ℓ.val + 1) -
            resonatingExtendedBasis ℂ s ℓ.val)
          ((P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s))‖ ^ 2 := by
  have hR : P.resonatingDSM s ω *ᵥ resonatingSubvec s xVec = faVec • resonatingInput ℂ p s := by
    by_cases hs : s.val + 1 < d
    · simpa [hx] using ((isPhasorBalance_normal_iff P hp hs ω fdVec faVec xVec).mp hBal).1
    · simpa [hx] using ((isPhasorBalance_marginal_iff P hp (by omega) ω fdVec faVec xVec).mp hBal).1
  have hxR := nonsing_inv_mulVec hAR (resonatingSubvec s xVec); rw [hR] at hxR
  rw [linkEnergyMax_def, linkExtension_stopped_resonating hx hℓ, ← hxR]

/-- Target-stage maximal elastic potential energy formula for links in the vibrating subsystem
(`s.val < ℓ.val`) under invertibility of `A_V(ω)` (holding in both normal and marginal regimes). -/
theorem linkEnergyMax_stopped_vibrating_of_isUnit {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) (hx : xVec s = 0)
    (hAV : IsUnit (P.vibratingDSM s ω)) {ℓ : Fin (d + 1)} (hℓ : s.val < ℓ.val) :
    linkEnergyMax P xVec ℓ =
      (1 / 2 : ℝ) * P.stiffness ℓ *
        ‖dotProduct (vibratingExtendedBasis ℂ s (ℓ.val + 1) -
            vibratingExtendedBasis ℂ s ℓ.val)
          ((P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s))‖ ^ 2 := by
  have hxV : vibratingSubvec s xVec =
      (P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s) := by
    by_cases hs : s.val + 1 < d
    · have hV : P.vibratingDSM s ω *ᵥ vibratingSubvec s xVec = fdVec • vibratingInput ℂ d s := by
        simpa [hx] using ((isPhasorBalance_normal_iff P hp hs ω fdVec faVec xVec).mp hBal).2.2
      have := nonsing_inv_mulVec hAV (vibratingSubvec s xVec); rw [hV] at this; exact this.symm
    · ext j; have := j.isLt; omega
  rw [linkEnergyMax_def, linkExtension_stopped_vibrating hx hℓ, hxV]

/-- Positive-damping target-stage maximal elastic energy for resonating links (`ℓ.val ≤ s.val`). -/
theorem linkEnergyMax_stopped_resonating {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) (hx : xVec s = 0)
    {ℓ : Fin (d + 1)} (hℓ : ℓ.val ≤ s.val) :
    linkEnergyMax P xVec ℓ =
      (1 / 2 : ℝ) * P.stiffness ℓ *
        ‖dotProduct (resonatingExtendedBasis ℂ s (ℓ.val + 1) -
            resonatingExtendedBasis ℂ s ℓ.val)
          ((P.resonatingDSM s ω)⁻¹ *ᵥ (faVec • resonatingInput ℂ p s))‖ ^ 2 :=
  linkEnergyMax_stopped_resonating_of_isUnit P hp hBal hx
    (resonatingDSM_isUnit_of_pos_damping P s hω hc) hℓ

/-- Positive-damping target-stage maximal elastic energy for vibrating links (`s.val < ℓ.val`). -/
theorem linkEnergyMax_stopped_vibrating {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) {fdVec faVec : ℂ} {xVec : Fin d → ℂ}
    (hBal : IsPhasorBalance P p ω fdVec faVec xVec) (hx : xVec s = 0)
    {ℓ : Fin (d + 1)} (hℓ : s.val < ℓ.val) :
    linkEnergyMax P xVec ℓ =
      (1 / 2 : ℝ) * P.stiffness ℓ *
        ‖dotProduct (vibratingExtendedBasis ℂ s (ℓ.val + 1) -
            vibratingExtendedBasis ℂ s ℓ.val)
          ((P.vibratingDSM s ω)⁻¹ *ᵥ (fdVec • vibratingInput ℂ d s))‖ ^ 2 :=
  linkEnergyMax_stopped_vibrating_of_isUnit P hp hBal hx
    (vibratingDSM_isUnit_of_pos_damping P s hω hc) hℓ

/-- Independence of target-stage maximal link elastic potential energies from target mass `m_s`,
disturbance phase, and absorber realization on chains agreeing on `(m_i)_{i ≠ s}`, `c`, `k` under
disturbances of equal amplitude `‖fd₁‖ = ‖fd₂‖`. -/
theorem linkEnergyMax_stopped_indep {d : ℕ} {P₁ P₂ : MassSpringChain d}
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P₁.damping ℓ)
    (hmass : ∀ i : Fin d, i ≠ s → P₁.mass i = P₂.mass i)
    (hdamp : P₁.damping = P₂.damping) (hstiff : P₁.stiffness = P₂.stiffness)
    {fd₁ fd₂ fa₁ fa₂ : ℂ} {xVec₁ xVec₂ : Fin d → ℂ} (hfd : ‖fd₁‖ = ‖fd₂‖)
    (hBal₁ : IsPhasorBalance P₁ p ω fd₁ fa₁ xVec₁) (hx₁ : xVec₁ s = 0)
    (hBal₂ : IsPhasorBalance P₂ p ω fd₂ fa₂ xVec₂) (hx₂ : xVec₂ s = 0)
    (ℓ : Fin (d + 1)) :
    linkEnergyMax P₁ xVec₁ ℓ = linkEnergyMax P₂ xVec₂ ℓ := by
  have hc₂ : ∀ k : Fin (d + 1), 0 < P₂.damping k := hdamp ▸ hc
  have hAR : P₁.resonatingDSM s ω = P₂.resonatingDSM s ω := by
    rw [resonatingDSM_eq_resonatingChain, resonatingDSM_eq_resonatingChain]
    congr 1; dsimp [resonatingChain]; congr 1
    · funext i; exact hmass _ fun h ↦ Nat.ne_of_lt i.isLt (Fin.mk.inj h)
    · funext k; exact congr_fun hdamp _
    · funext k; exact congr_fun hstiff _
  have hAV : P₁.vibratingDSM s ω = P₂.vibratingDSM s ω := by
    rw [vibratingDSM_eq_vibratingChain, vibratingDSM_eq_vibratingChain]
    congr 1; dsimp [vibratingChain]; congr 1
    · funext j; exact hmass _ fun h ↦ by have := Fin.mk.inj h; omega
    · funext k; exact congr_fun hdamp _
    · funext k; exact congr_fun hstiff _
  by_cases hℓ : ℓ.val ≤ s.val
  · have haR : P₁.resonatingCoupling s ω = P₂.resonatingCoupling s ω := by
      ext i; rw [resonatingCoupling_eq, resonatingCoupling_eq, hdamp, hstiff]
    have haV : P₁.vibratingCoupling s ω = P₂.vibratingCoupling s ω := by
      ext j; rw [vibratingCoupling_eq, vibratingCoupling_eq, hdamp, hstiff]
    have hRT : P₁.resonatingTransfer p s ω = P₂.resonatingTransfer p s ω := by
      rw [MassSpringChain.resonatingTransfer_def, MassSpringChain.resonatingTransfer_def, haR, hAR]
    have hVT : P₁.vibratingTransfer s ω = P₂.vibratingTransfer s ω := by
      rw [MassSpringChain.vibratingTransfer_def, MassSpringChain.vibratingTransfer_def, haV, hAV]
    have hSF : stoppedAbsorberForce P₁ p s ω 1 = stoppedAbsorberForce P₂ p s ω 1 := by
      rw [stoppedAbsorberForce_def, stoppedAbsorberForce_def, stoppedAbsorberForceNormal_def,
        stoppedAbsorberForceNormal_def, stoppedAbsorberForceMarginal_def,
        stoppedAbsorberForceMarginal_def, hRT, hVT]
    have hfa_mul : ∀ (P : MassSpringChain d) (fd : ℂ),
        stoppedAbsorberForce P p s ω fd = stoppedAbsorberForce P p s ω 1 * fd := fun P fd ↦ by
      rw [stoppedAbsorberForce_def, stoppedAbsorberForce_def, stoppedAbsorberForceNormal_def,
        stoppedAbsorberForceNormal_def, stoppedAbsorberForceMarginal_def,
        stoppedAbsorberForceMarginal_def]
      split_ifs <;> ring
    have hfa₁ := ((total_absorber_force P₁ hp hω hc hBal₁).1.mp hx₁).trans (hfa_mul P₁ fd₁)
    have hfa₂ := ((total_absorber_force P₂ hp hω hc₂ hBal₂).1.mp hx₂).trans (hfa_mul P₂ fd₂)
    have hnorm_fa : ‖fa₁‖ = ‖fa₂‖ := by rw [hfa₁, hfa₂, norm_mul, norm_mul, hSF, hfd]
    rw [linkEnergyMax_stopped_resonating P₁ hp hω hc hBal₁ hx₁ hℓ,
      linkEnergyMax_stopped_resonating P₂ hp hω hc₂ hBal₂ hx₂ hℓ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hstiff, hAR, hnorm_fa]
  · rw [linkEnergyMax_stopped_vibrating P₁ hp hω hc hBal₁ hx₁ (Nat.lt_of_not_ge hℓ),
      linkEnergyMax_stopped_vibrating P₂ hp hω hc₂ hBal₂ hx₂ (Nat.lt_of_not_ge hℓ),
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hstiff, hAV, hfd]

/-- Absorber control authority alone cannot redistribute target-stage link elastic energies: any
change in `linkEnergyMax` at equal `(ω, ‖fd‖)` requires modifying `m_i` (`i ≠ s`), `c`, or `k`. -/
theorem control_authority_cannot_redistribute_link_energies {d : ℕ}
    {P₁ P₂ : MassSpringChain d} {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc₁ : ∀ ℓ : Fin (d + 1), 0 < P₁.damping ℓ)
    {fd₁ fd₂ fa₁ fa₂ : ℂ} {xVec₁ xVec₂ : Fin d → ℂ} (hfd : ‖fd₁‖ = ‖fd₂‖)
    (hBal₁ : IsPhasorBalance P₁ p ω fd₁ fa₁ xVec₁) (hx₁ : xVec₁ s = 0)
    (hBal₂ : IsPhasorBalance P₂ p ω fd₂ fa₂ xVec₂) (hx₂ : xVec₂ s = 0)
    {ℓ : Fin (d + 1)} (hne : linkEnergyMax P₁ xVec₁ ℓ ≠ linkEnergyMax P₂ xVec₂ ℓ) :
    (∃ i : Fin d, i ≠ s ∧ P₁.mass i ≠ P₂.mass i) ∨
      P₁.damping ≠ P₂.damping ∨ P₁.stiffness ≠ P₂.stiffness := by
  by_contra h; push Not at h; rcases h with ⟨hmass, hdamp, hstiff⟩
  exact hne (linkEnergyMax_stopped_indep hp hω hc₁ hmass hdamp hstiff hfd hBal₁ hx₁ hBal₂ hx₂ ℓ)

/-! ### General Network Transfer-Function Extension -/

/-- Scalar transfer function `G₁ = (A⁻¹ B_a)_s` from absorber force to target coordinate `x⃗_s`. -/
noncomputable def networkTransferG1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Ba : ι → ℂ) (s : ι) : ℂ := (A⁻¹ *ᵥ Ba) s

theorem networkTransferG1_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Ba : ι → ℂ) (s : ι) : networkTransferG1 A Ba s = (A⁻¹ *ᵥ Ba) s := by rfl

@[simp]
theorem networkTransferG1_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Ba : ι → ℂ) (s : ι) : networkTransferG1 A Ba s = (A⁻¹ *ᵥ Ba) s := by rfl

/-- Scalar transfer function `G₂ = (A⁻¹ B_d)_s` from disturbance force to target coordinate. -/
noncomputable def networkTransferG2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Bd : ι → ℂ) (s : ι) : ℂ := (A⁻¹ *ᵥ Bd) s

theorem networkTransferG2_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Bd : ι → ℂ) (s : ι) : networkTransferG2 A Bd s = (A⁻¹ *ᵥ Bd) s := by rfl

@[simp]
theorem networkTransferG2_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (Bd : ι → ℂ) (s : ι) : networkTransferG2 A Bd s = (A⁻¹ *ᵥ Bd) s := by rfl

/-- General finite-DOF network target-stopping law `x⃗_s = 0 ↔ f⃗_a = -G₁⁻¹ G₂ f⃗_d`. -/
theorem network_stopped_iff_absorberForce {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {Ba Bd : ι → ℂ} {s : ι}
    (hG1 : networkTransferG1 A Ba s ≠ 0) {fdVec faVec : ℂ} {xVec : ι → ℂ}
    (hBal : A *ᵥ xVec = fdVec • Bd + faVec • Ba) :
    xVec s = 0 ↔ faVec = -(networkTransferG1 A Ba s)⁻¹ * networkTransferG2 A Bd s * fdVec := by
  have hx : xVec = fdVec • (A⁻¹ *ᵥ Bd) + faVec • (A⁻¹ *ᵥ Ba) := by
    have h1 := nonsing_inv_mulVec hA xVec
    rw [hBal, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1; exact h1.symm
  have hxs : xVec s = fdVec * networkTransferG2 A Bd s + faVec * networkTransferG1 A Ba s := by
    rw [hx]; rfl
  rw [hxs]; constructor
  · intro h0; apply mul_right_cancel₀ hG1
    have hinv := inv_mul_cancel₀ hG1
    linear_combination h0 + networkTransferG2 A Bd s * fdVec * hinv
  · intro hfa; rw [hfa]; have hinv := inv_mul_cancel₀ hG1
    linear_combination -networkTransferG2 A Bd s * fdVec * hinv

/-- In any invertible finite-DOF linear network with `G₁(s) ≠ 0`, when `x⃗_s = 0` is achieved,
every pairwise relative displacement amplitude `‖x⃗_i - x⃗_j‖` depends solely on `(A, B_a, B_d, s)`
and `‖f⃗_d‖`, independently of how the absorber force `f⃗_a` is generated. -/
theorem network_stopped_rel_disp_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {Ba Bd : ι → ℂ} {s : ι}
    (hG1 : networkTransferG1 A Ba s ≠ 0)
    {fd₁ fd₂ fa₁ fa₂ : ℂ} {xVec₁ xVec₂ : ι → ℂ} (hfd : ‖fd₁‖ = ‖fd₂‖)
    (hBal₁ : A *ᵥ xVec₁ = fd₁ • Bd + fa₁ • Ba) (hx₁ : xVec₁ s = 0)
    (hBal₂ : A *ᵥ xVec₂ = fd₂ • Bd + fa₂ • Ba) (hx₂ : xVec₂ s = 0) (i j : ι) :
    ‖xVec₁ i - xVec₁ j‖ = ‖xVec₂ i - xVec₂ j‖ := by
  have hrel : ∀ (fd fa : ℂ) (x : ι → ℂ), A *ᵥ x = fd • Bd + fa • Ba → x s = 0 →
      ‖x i - x j‖ = ‖fd‖ * ‖((A⁻¹ *ᵥ Bd) i - (A⁻¹ *ᵥ Bd) j) -
          (networkTransferG1 A Ba s)⁻¹ * networkTransferG2 A Bd s *
            ((A⁻¹ *ᵥ Ba) i - (A⁻¹ *ᵥ Ba) j)‖ := fun fd fa x hBal hx0 ↦ by
    have hfa := (network_stopped_iff_absorberForce hA hG1 hBal).mp hx0
    have hx := nonsing_inv_mulVec hA x
    rw [hBal, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hx
    have hdiff : x i - x j = fd * (((A⁻¹ *ᵥ Bd) i - (A⁻¹ *ᵥ Bd) j) -
          (networkTransferG1 A Ba s)⁻¹ * networkTransferG2 A Bd s *
            ((A⁻¹ *ᵥ Ba) i - (A⁻¹ *ᵥ Ba) j)) := by
      rw [← hx, hfa]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, norm_mul]
  rw [hrel fd₁ fa₁ xVec₁ hBal₁ hx₁, hrel fd₂ fa₂ xVec₂ hBal₂ hx₂, hfd]

/-- Non-vanishing of `G₁(i ω)` from absorber `p` to target `s` for `p < s` (`c > 0`, `ω ≠ 0`). -/
theorem networkTransferG1_chain_ne_zero {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) :
    networkTransferG1 (P.dynamicStiffness ω) (absorberInput ℂ p) s ≠ 0 := by
  intro hzero
  have hA := dynamicStiffness_isUnit_of_pos_damping P hω hc
  have hBal : IsPhasorBalance P p ω 0 1 ((P.dynamicStiffness ω)⁻¹ *ᵥ absorberInput ℂ p) := by
    rw [isPhasorBalance_iff, zero_smul, one_smul, zero_add]; exact mulVec_nonsing_inv hA _
  have h1 := (total_absorber_force P hp hω hc hBal).1.mp hzero
  rw [stoppedAbsorberForce_def, stoppedAbsorberForceNormal_def,
    stoppedAbsorberForceMarginal_def] at h1
  split_ifs at h1 <;> simp at h1

/-- Compatibility of `-G₁(i ω)⁻¹ G₂(i ω) f⃗_d` with `stoppedAbsorberForce P p s ω fdVec`. -/
theorem network_absorberForce_eq_stoppedAbsorberForce {d : ℕ} (P : MassSpringChain d)
    {p s : Fin d} (hp : p < s) {ω : ℝ} (hω : ω ≠ 0)
    (hc : ∀ ℓ : Fin (d + 1), 0 < P.damping ℓ) (fdVec : ℂ) :
    -(networkTransferG1 (P.dynamicStiffness ω) (absorberInput ℂ p) s)⁻¹ *
        networkTransferG2 (P.dynamicStiffness ω) (disturbanceInput ℂ d) s * fdVec =
      stoppedAbsorberForce P p s ω fdVec := by
  have hA := dynamicStiffness_isUnit_of_pos_damping P hω hc
  have hG1 := networkTransferG1_chain_ne_zero P hp hω hc
  let fa₀ := stoppedAbsorberForce P p s ω fdVec
  let xVec := (P.dynamicStiffness ω)⁻¹ *ᵥ (fdVec • disturbanceInput ℂ d + fa₀ • absorberInput ℂ p)
  have hAx : P.dynamicStiffness ω *ᵥ xVec =
      fdVec • disturbanceInput ℂ d + fa₀ • absorberInput ℂ p := mulVec_nonsing_inv hA _
  have hx0 : xVec s = 0 :=
    (total_absorber_force P hp hω hc ((isPhasorBalance_iff P p ω fdVec fa₀ xVec).mpr hAx)).1.mpr rfl
  exact ((network_stopped_iff_absorberForce hA hG1 hAx).mp hx0).symm

end Papers.arxiv_2505_23608
