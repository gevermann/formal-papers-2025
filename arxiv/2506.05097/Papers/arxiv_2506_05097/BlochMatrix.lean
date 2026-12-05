module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_05097.Basic

/-!
# Trace-Adapted Hermitian Bases, Bloch Matrices, and Unitality/Trace Criteria

Formalizes the trace-adapted Hilbert-Schmidt orthonormal Hermitian basis structure on
$M_d(\mathbb{C})$, its canonical instantiation by normalized Heisenberg-Weyl observables
$Q_{k,l} / \sqrt{d}$, the real Bloch matrix representation
$R = \begin{bmatrix} R_{00} & t \\ s & \Delta \end{bmatrix}$ of linear maps between matrix
algebras, and the sharp Bloch characterizations of unitality and trace preservation together with
the $d_1 = d_2 = 2$ row/column block-convention counterexample.

## Main declarations

* `Papers.arxiv_2506_05097.HermitianONB`: trace-adapted Hilbert-Schmidt orthonormal Hermitian
  basis of $M_d(\mathbb{C})$ with normalized identity $\Gamma_0 = I_d / \sqrt{d}$.
* `Papers.arxiv_2506_05097.hwIndexEquiv`, `Papers.arxiv_2506_05097.hwHermitianONB`:
  canonical row-major indexing and instantiation of `HermitianONB` by normalized Heisenberg-Weyl
  observables $Q_{k,l} / \sqrt{d}$.
* `Papers.arxiv_2506_05097.blochMatrix`, `Papers.arxiv_2506_05097.blochScalar`,
  `Papers.arxiv_2506_05097.blochRowVec`, `Papers.arxiv_2506_05097.blochColVec`,
  `Papers.arxiv_2506_05097.blochCore`: real Bloch matrix $R$ and its block decomposition.
* `Papers.arxiv_2506_05097.isUnitalMap_iff_bloch`,
  `Papers.arxiv_2506_05097.isTracePreservingMap_iff_bloch`,
  `Papers.arxiv_2506_05097.isUnitalMap_iff_bloch_of_row_eq_col`: Bloch characterizations of
  unital and trace-preserving star-preserving linear maps, together with
  `counterexample_prop43_fin_two`.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 4.2
  (lines 903–930): Eq. `\label{map}` and Proposition `\label{unital1}`.
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Trace-adapted orthonormal Hermitian bases and Bloch matrix blocks -/

/-- A Hilbert-Schmidt orthonormal family of $d^2$ Hermitian matrices in $M_d(\mathbb{C})$ whose
zeroth element is the normalized identity $I_d / \sqrt{d}$. -/
@[ext]
structure HermitianONB (d : ℕ) [NeZero d] where
  /-- The indexed family of $d^2$ basis matrices in $M_d(\mathbb{C})$. -/
  elem : Fin (d ^ 2) → Matrix (Fin d) (Fin d) ℂ
  /-- Every basis matrix is Hermitian. -/
  isHermitian : ∀ α, (elem α).IsHermitian
  /-- The zeroth basis matrix is $I_d / \sqrt{d}$. -/
  zero_eq : elem ⟨0, Nat.pow_pos (NeZero.pos d)⟩ = ((1 / Real.sqrt d : ℝ) : ℂ) • 1
  /-- Hilbert-Schmidt orthonormality
  $\mathrm{Tr}(\Gamma_\alpha \Gamma_\beta) = \delta_{\alpha\beta}$. -/
  trace_mul : ∀ α β, (elem α * elem β).trace = if α = β then 1 else 0

/-- The index subtype $\{1, \dots, d^2 - 1\}$ of traceless basis elements in `Fin (d ^ 2)`. -/
abbrev TracelessIdx (d : ℕ) : Type := {α : Fin (d ^ 2) // α.val ≠ 0}

private abbrev zeroFinSq (d : ℕ) [NeZero d] : Fin (d ^ 2) :=
  ⟨0, Nat.pow_pos (NeZero.pos d)⟩

/-- Split a sum over `Fin (d ^ 2)` into its zeroth component and its traceless components. -/
theorem fin_sq_split_sum {d : ℕ} [NeZero d] {M : Type*} [AddCommMonoid M]
    (f : Fin (d ^ 2) → M) :
    ∑ α : Fin (d ^ 2), f α =
      f ⟨0, Nat.pow_pos (NeZero.pos d)⟩ + ∑ α : TracelessIdx d, f α.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun α : Fin (d ^ 2) ↦ α.val = 0) f]
  congr 1
  refine Finset.sum_eq_single (⟨zeroFinSq d, rfl⟩ : {α : Fin (d ^ 2) // α.val = 0})
    (fun b _ hb ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  exfalso
  apply hb
  ext
  exact b.2

namespace HermitianONB

section BasisAPI

variable {d : ℕ} [NeZero d] (B : HermitianONB d)

/-- The zeroth basis matrix has trace $\sqrt{d}$. -/
theorem trace_zero :
    (B.elem ⟨0, Nat.pow_pos (NeZero.pos d)⟩).trace = (Real.sqrt d : ℂ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_ne : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  rw [B.zero_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hreal : (1 / Real.sqrt d : ℝ) * (d : ℝ) = Real.sqrt d := by
    calc
      (1 / Real.sqrt d : ℝ) * d = (Real.sqrt d * Real.sqrt d) / Real.sqrt d := by
        rw [Real.mul_self_sqrt hd_pos.le]; ring
      _ = Real.sqrt d := mul_div_cancel_right₀ _ hsqrt_ne
  exact_mod_cast hreal

/-- Every non-zeroth element of a `HermitianONB` is traceless. -/
theorem trace_of_ne_zero {α : Fin (d ^ 2)} (hα : α.val ≠ 0) :
    (B.elem α).trace = 0 := by
  have hne : zeroFinSq d ≠ α := fun h ↦ hα (congrArg Fin.val h.symm)
  have htr := B.trace_mul (zeroFinSq d) α
  simp only [hne, ↓reduceIte] at htr
  rw [B.zero_eq, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul] at htr
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc_ne : ((1 / Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr hd_pos)
  exact (mul_eq_zero.mp htr).resolve_left hc_ne

/-- A `HermitianONB` is $\mathbb{C}$-linearly independent in $M_d(\mathbb{C})$. -/
theorem linearIndependent : LinearIndependent ℂ B.elem := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  have hmul : (B.elem β * ∑ α : Fin (d ^ 2), c α • B.elem α).trace = 0 := by
    rw [hc, mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, Matrix.trace_sum] at hmul
  have hterm : ∀ α : Fin (d ^ 2),
      (B.elem β * (c α • B.elem α)).trace = if β = α then c α else 0 := by
    intro α
    rw [mul_smul_comm, Matrix.trace_smul, B.trace_mul, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hterm] at hmul
  simpa using hmul

/-- A `HermitianONB` viewed as a $\mathbb{C}$-basis of $M_d(\mathbb{C})$. -/
noncomputable def toBasis : Module.Basis (Fin (d ^ 2)) ℂ (Matrix (Fin d) (Fin d) ℂ) := by
  have : Nonempty (Fin (d ^ 2)) := ⟨zeroFinSq d⟩
  refine basisOfLinearIndependentOfCardEqFinrank B.linearIndependent ?_
  rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

/-- Hilbert-Schmidt basis expansion $X = \sum_{\alpha} \mathrm{Tr}(\Gamma_\alpha X) \Gamma_\alpha$
for every matrix $X \in M_d(\mathbb{C})$. -/
theorem sum_trace_smul_elem (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ α : Fin (d ^ 2), (B.elem α * X).trace • B.elem α := by
  have hbasis_eq : ∀ α, B.toBasis α = B.elem α := fun α ↦ by
    simp [toBasis]
  have hexp := (B.toBasis.sum_repr X).symm
  refine hexp.trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  rw [hbasis_eq]
  suffices hrepr : B.toBasis.repr X β = (B.elem β * X).trace by rw [hrepr]
  have hmul := congrArg (fun M ↦ (B.elem β * M).trace) hexp
  rw [Finset.mul_sum, Matrix.trace_sum] at hmul
  have hterm : ∀ α : Fin (d ^ 2),
      (B.elem β * (B.toBasis.repr X α • B.toBasis α)).trace =
        if β = α then B.toBasis.repr X α else 0 := by
    intro α
    rw [hbasis_eq, mul_smul_comm, Matrix.trace_smul, B.trace_mul, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hterm] at hmul
  simpa using hmul.symm

/-- For Hermitian $X$, every Hilbert-Schmidt coordinate $\mathrm{Tr}(\Gamma_\alpha X)$ has zero
imaginary part. -/
theorem im_trace_mul_of_isHermitian {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
    (α : Fin (d ^ 2)) :
    (B.elem α * X).trace.im = 0 := by
  have hconj : star (B.elem α * X).trace = (B.elem α * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, (B.isHermitian α).eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For Hermitian $X$, $\mathrm{Tr}(\Gamma_\alpha X)$ equals its real part coerced to
$\mathbb{C}$. -/
theorem trace_mul_eq_ofReal_re {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
    (α : Fin (d ^ 2)) :
    (B.elem α * X).trace = (((B.elem α * X).trace).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [B.im_trace_mul_of_isHermitian hX α]

/-- Parseval identity $\sum_\alpha (\mathrm{Re}\,\mathrm{Tr}(\Gamma_\alpha X))^2 =
\mathrm{Re}\,\mathrm{Tr}(X^2)$ for Hermitian matrices $X \in M_d(\mathbb{C})$. -/
theorem sum_sq_re_trace_mul {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    ∑ α : Fin (d ^ 2), ((B.elem α * X).trace).re ^ 2 = (X * X).trace.re := by
  have hprod :
      (X * X).trace = ∑ α : Fin (d ^ 2), ((((B.elem α * X).trace).re ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [B.sum_trace_smul_elem X]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    have hterm : ∀ β : Fin (d ^ 2),
        ((B.elem α * X).trace • B.elem α * ((B.elem β * X).trace • B.elem β)).trace =
          if α = β then ((((B.elem α * X).trace).re ^ 2 : ℝ) : ℂ) else 0 := by
      intro β
      rw [smul_mul_smul, Matrix.trace_smul, B.trace_mul, smul_eq_mul]
      split_ifs with h
      · subst h
        set r : ℝ := ((B.elem α * X).trace).re
        have hr : (B.elem α * X).trace = (r : ℂ) := B.trace_mul_eq_ofReal_re hX α
        rw [hr, Complex.ofReal_pow]
        ring
      · ring
    simp_rw [hterm]
    simp
  rw [hprod, ← Complex.ofReal_sum, Complex.ofReal_re]

end BasisAPI

end HermitianONB

/-! ### Canonical Heisenberg-Weyl orthonormal Hermitian basis -/

/-- Row-major bijection `Fin (d ^ 2) ≃ Fin d × Fin d` mapping `α` to `(α / d, α % d)` and sending
`0` to `(0, 0)`. -/
def hwIndexEquiv (d : ℕ) [NeZero d] : Fin (d ^ 2) ≃ Fin d × Fin d where
  toFun α :=
    (⟨α.val / d, Nat.div_lt_of_lt_mul (by simpa [sq, mul_comm] using α.isLt)⟩,
     ⟨α.val % d, Nat.mod_lt _ (NeZero.pos d)⟩)
  invFun kl :=
    ⟨kl.1.val * d + kl.2.val, by
      have h1 : kl.1.val + 1 ≤ d := kl.1.isLt
      have h2 : kl.2.val < d := kl.2.isLt
      calc
        kl.1.val * d + kl.2.val < kl.1.val * d + d := by omega
        _ = (kl.1.val + 1) * d := by ring
        _ ≤ d * d := Nat.mul_le_mul_right d h1
        _ = d ^ 2 := (sq d).symm⟩
  left_inv α := by
    ext
    dsimp only
    rw [mul_comm, Nat.div_add_mod]
  right_inv kl := by
    rcases kl with ⟨k, l⟩
    ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div (NeZero.pos d), Nat.div_eq_of_lt l.isLt, add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l.isLt]

theorem hwIndexEquiv_apply (d : ℕ) [NeZero d] (α : Fin (d ^ 2)) :
    hwIndexEquiv d α =
      (⟨α.val / d, Nat.div_lt_of_lt_mul (by simpa [sq, mul_comm] using α.isLt)⟩,
       ⟨α.val % d, Nat.mod_lt _ (NeZero.pos d)⟩) := by rfl

@[simp]
theorem hwIndexEquiv_symm_apply (d : ℕ) [NeZero d] (kl : Fin d × Fin d) :
    ((hwIndexEquiv d).symm kl).val = kl.1.val * d + kl.2.val := by rfl

@[simp]
theorem hwIndexEquiv_zero (d : ℕ) [NeZero d] :
    hwIndexEquiv d 0 = (0, 0) := by
  ext <;> simp [hwIndexEquiv_apply]

/-- Canonical instantiation of `HermitianONB d` by the normalized Heisenberg-Weyl observables
$\Gamma_\alpha = Q_{k_\alpha, l_\alpha} / \sqrt{d}$. -/
noncomputable def hwHermitianONB (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) :
    HermitianONB d where
  elem α := ((1 / Real.sqrt d : ℝ) : ℂ) •
    hwObservable d χ (hwIndexEquiv d α).1.val (hwIndexEquiv d α).2.val
  isHermitian α := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_hwObservable]
  zero_eq := by
    simp [hwObservable_zero_zero d hχ]
  trace_mul α β := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rw [smul_mul_smul, Matrix.trace_smul,
      ← conjTranspose_hwObservable d χ (hwIndexEquiv d α).1.val (hwIndexEquiv d α).2.val,
      trace_conjTranspose_hwObservable_mul d hχ]
    by_cases h : α = β
    · subst h
      simp only [and_self, ↓reduceIte, smul_eq_mul]
      have hreal : (1 / Real.sqrt d : ℝ) * (1 / Real.sqrt d : ℝ) * (d : ℝ) = 1 := by
        have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
        have hne : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
        field_simp [hne]
        linarith
      exact_mod_cast hreal
    · have hpair : ¬ ((hwIndexEquiv d α).1 = (hwIndexEquiv d β).1 ∧
          (hwIndexEquiv d α).2 = (hwIndexEquiv d β).2) := by
        intro hp
        exact h ((hwIndexEquiv d).injective (Prod.ext hp.1 hp.2))
      simp [h, hpair]

@[simp]
theorem hwHermitianONB_elem (d : ℕ) [NeZero d] {χ : ℂ} (hχ : IsHWPhase χ) (α : Fin (d ^ 2)) :
    (hwHermitianONB d hχ).elem α = ((1 / Real.sqrt d : ℝ) : ℂ) •
      hwObservable d χ (hwIndexEquiv d α).1.val (hwIndexEquiv d α).2.val := by rfl

/-! ### Bloch matrix and block decomposition -/

section BlochBlocks

variable {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]

/-- Real Bloch matrix $R_{\beta\alpha} = \mathrm{Re}\,\mathrm{Tr}(\Omega_\beta \Phi(\Gamma_\alpha))$
of a linear map $\Phi : M_{d_1}(\mathbb{C}) \to M_{d_2}(\mathbb{C})$ with respect to orthonormal
Hermitian bases `B₁` and `B₂`. -/
noncomputable def blochMatrix (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₂ ^ 2)) (Fin (d₁ ^ 2)) ℝ :=
  Matrix.of fun β α ↦ ((B₂.elem β * Φ (B₁.elem α)).trace).re

theorem blochMatrix_def (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    blochMatrix B₁ B₂ Φ = Matrix.of fun β α ↦ ((B₂.elem β * Φ (B₁.elem α)).trace).re := by rfl

@[simp]
theorem blochMatrix_apply (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (β : Fin (d₂ ^ 2)) (α : Fin (d₁ ^ 2)) :
    blochMatrix B₁ B₂ Φ β α = ((B₂.elem β * Φ (B₁.elem α)).trace).re := by rfl

/-- Action of a star-preserving linear map $\Phi$ on a basis element $\Gamma_\alpha$ in terms of
its Bloch matrix: $\Phi(\Gamma_\alpha) = \sum_\beta R_{\beta\alpha} \Omega_\beta$. -/
theorem apply_elem_eq_sum_blochMatrix (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ) (α : Fin (d₁ ^ 2)) :
    Φ (B₁.elem α) =
      ∑ β : Fin (d₂ ^ 2), (blochMatrix B₁ B₂ Φ β α : ℂ) • B₂.elem β := by
  have hHerm : (Φ (B₁.elem α)).IsHermitian := hΦ.isHermitian (B₁.isHermitian α)
  conv_lhs => rw [B₂.sum_trace_smul_elem (Φ (B₁.elem α))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [blochMatrix_apply, ← B₂.trace_mul_eq_ofReal_re hHerm β]

/-- Top-left scalar block $R_{00}$ of the Bloch matrix $R$. -/
noncomputable def blochScalar (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : ℝ :=
  blochMatrix B₁ B₂ Φ ⟨0, Nat.pow_pos (NeZero.pos d₂)⟩ ⟨0, Nat.pow_pos (NeZero.pos d₁)⟩

theorem blochScalar_def (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    blochScalar B₁ B₂ Φ =
      blochMatrix B₁ B₂ Φ ⟨0, Nat.pow_pos (NeZero.pos d₂)⟩
        ⟨0, Nat.pow_pos (NeZero.pos d₁)⟩ := by rfl

/-- Top-right row block $t = (R_{0,\alpha})_{\alpha > 0} \in \mathbb{R}^{d_1^2 - 1}$ of $R$ in
Euclidean $L^2$ norm. -/
noncomputable def blochRowVec (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    EuclideanSpace ℝ (TracelessIdx d₁) :=
  WithLp.toLp 2 fun α ↦ blochMatrix B₁ B₂ Φ ⟨0, Nat.pow_pos (NeZero.pos d₂)⟩ α.1

theorem blochRowVec_def (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    blochRowVec B₁ B₂ Φ =
      WithLp.toLp 2 fun α ↦ blochMatrix B₁ B₂ Φ ⟨0, Nat.pow_pos (NeZero.pos d₂)⟩ α.1 := by rfl

@[simp]
theorem blochRowVec_apply (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (α : TracelessIdx d₁) :
    (blochRowVec B₁ B₂ Φ).ofLp α =
      blochMatrix B₁ B₂ Φ ⟨0, Nat.pow_pos (NeZero.pos d₂)⟩ α.1 := by rfl

/-- Bottom-left column block $s = (R_{\beta,0})_{\beta > 0} \in \mathbb{R}^{d_2^2 - 1}$ of $R$ in
Euclidean $L^2$ norm. -/
noncomputable def blochColVec (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    EuclideanSpace ℝ (TracelessIdx d₂) :=
  WithLp.toLp 2 fun β ↦ blochMatrix B₁ B₂ Φ β.1 ⟨0, Nat.pow_pos (NeZero.pos d₁)⟩

theorem blochColVec_def (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    blochColVec B₁ B₂ Φ =
      WithLp.toLp 2 fun β ↦ blochMatrix B₁ B₂ Φ β.1 ⟨0, Nat.pow_pos (NeZero.pos d₁)⟩ := by rfl

@[simp]
theorem blochColVec_apply (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (β : TracelessIdx d₂) :
    (blochColVec B₁ B₂ Φ).ofLp β =
      blochMatrix B₁ B₂ Φ β.1 ⟨0, Nat.pow_pos (NeZero.pos d₁)⟩ := by rfl

/-- Bottom-right traceless core block $\Delta = (R_{\beta\alpha})_{\beta,\alpha > 0}$ of $R$. -/
noncomputable def blochCore (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (TracelessIdx d₂) (TracelessIdx d₁) ℝ :=
  Matrix.of fun β α ↦ blochMatrix B₁ B₂ Φ β.1 α.1

theorem blochCore_def (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    blochCore B₁ B₂ Φ = Matrix.of fun β α ↦ blochMatrix B₁ B₂ Φ β.1 α.1 := by rfl

@[simp]
theorem blochCore_apply (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (β : TracelessIdx d₂) (α : TracelessIdx d₁) :
    blochCore B₁ B₂ Φ β α = blochMatrix B₁ B₂ Φ β.1 α.1 := by rfl

end BlochBlocks

/-! ### Bloch characterizations of unitality and trace preservation -/

section BlochUnitalTrace

variable {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]

/-- A star-preserving linear map $\Phi : M_{d_1}(\mathbb{C}) \to M_{d_2}(\mathbb{C})$ is unital if
and only if its left column block vanishes ($s = 0$) and $R_{00} = \sqrt{d_2 / d_1}$. -/
theorem isUnitalMap_iff_bloch (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ) :
    IsUnitalMap Φ ↔
      blochColVec B₁ B₂ Φ = 0 ∧ blochScalar B₁ B₂ Φ = Real.sqrt (d₂ / d₁) := by
  have hd₁ : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (NeZero.pos d₁)
  have hd₂ : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (NeZero.pos d₂)
  have hs₁ : Real.sqrt d₁ ≠ 0 := Real.sqrt_ne_zero'.mpr hd₁
  have hs₂ : Real.sqrt d₂ ≠ 0 := Real.sqrt_ne_zero'.mpr hd₂
  have h1_eq : (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
      (Real.sqrt d₁ : ℂ) • B₁.elem (zeroFinSq d₁) := by
    rw [B₁.zero_eq, smul_smul, ← Complex.ofReal_mul]
    have hmul : Real.sqrt d₁ * (1 / Real.sqrt d₁) = 1 := mul_one_div_cancel hs₁
    rw [hmul, Complex.ofReal_one, one_smul]
  have h2_eq : (1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
      (Real.sqrt d₂ : ℂ) • B₂.elem (zeroFinSq d₂) := by
    rw [B₂.zero_eq, smul_smul, ← Complex.ofReal_mul]
    have hmul : Real.sqrt d₂ * (1 / Real.sqrt d₂) = 1 := mul_one_div_cancel hs₂
    rw [hmul, Complex.ofReal_one, one_smul]
  rw [isUnitalMap_iff]
  constructor
  · intro hunital
    have hΦ0 : Φ (B₁.elem (zeroFinSq d₁)) =
        ((Real.sqrt (d₂ / d₁) : ℝ) : ℂ) • B₂.elem (zeroFinSq d₂) := by
      have hsc : (Real.sqrt d₁ : ℂ) ≠ 0 := by exact_mod_cast hs₁
      apply smul_right_injective _ hsc
      dsimp only
      rw [← map_smul, ← h1_eq, hunital, h2_eq, smul_smul, ← Complex.ofReal_mul,
        Real.sqrt_div hd₂.le, mul_div_cancel₀ _ hs₁]
    constructor
    · ext β
      rw [PiLp.zero_apply, blochColVec_apply, blochMatrix_apply, hΦ0, mul_smul_comm,
        Matrix.trace_smul, B₂.trace_mul]
      have hne : β.1 ≠ 0 := fun h ↦ β.2 (congrArg Fin.val h)
      simp [hne]
    · rw [blochScalar_def, blochMatrix_apply, hΦ0, mul_smul_comm, Matrix.trace_smul,
        B₂.trace_mul]
      simp
  · rintro ⟨hcol, hsc⟩
    rw [h1_eq, map_smul, apply_elem_eq_sum_blochMatrix B₁ B₂ hΦ, fin_sq_split_sum]
    have hsum0 : ∑ β : TracelessIdx d₂,
        (blochMatrix B₁ B₂ Φ β.1 (zeroFinSq d₁) : ℂ) • B₂.elem β.1 = 0 := by
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hb : blochMatrix B₁ B₂ Φ β.1 (zeroFinSq d₁) = 0 := by
        simpa [blochColVec_apply] using congrArg (fun v ↦ v.ofLp β) hcol
      rw [hb, Complex.ofReal_zero, zero_smul]
    rw [hsum0, add_zero, ← blochScalar_def, hsc, h2_eq, smul_smul, ← Complex.ofReal_mul,
      Real.sqrt_div hd₂.le, mul_div_cancel₀ _ hs₁]

/-- A star-preserving linear map $\Phi : M_{d_1}(\mathbb{C}) \to M_{d_2}(\mathbb{C})$ is
trace-preserving if and only if its top row block vanishes ($t = 0$) and
$R_{00} = \sqrt{d_1 / d_2}$. -/
theorem isTracePreservingMap_iff_bloch (B₁ : HermitianONB d₁) (B₂ : HermitianONB d₂)
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ) :
    Matrix.IsTracePreservingMap Φ ↔
      blochRowVec B₁ B₂ Φ = 0 ∧ blochScalar B₁ B₂ Φ = Real.sqrt (d₁ / d₂) := by
  have hd₁ : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (NeZero.pos d₁)
  have hd₂ : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (NeZero.pos d₂)
  have hs₂ : Real.sqrt d₂ ≠ 0 := Real.sqrt_ne_zero'.mpr hd₂
  have htr_elem : ∀ α : Fin (d₁ ^ 2),
      (Φ (B₁.elem α)).trace =
        ((blochMatrix B₁ B₂ Φ (zeroFinSq d₂) α * Real.sqrt d₂ : ℝ) : ℂ) := by
    intro α
    rw [apply_elem_eq_sum_blochMatrix B₁ B₂ hΦ α, Matrix.trace_sum, fin_sq_split_sum]
    have hsum0 : ∑ β : TracelessIdx d₂,
        ((blochMatrix B₁ B₂ Φ β.1 α : ℂ) • B₂.elem β.1).trace = 0 := by
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [Matrix.trace_smul, B₂.trace_of_ne_zero β.2, smul_zero]
    rw [hsum0, add_zero, Matrix.trace_smul, B₂.trace_zero, smul_eq_mul, Complex.ofReal_mul]
  rw [Matrix.isTracePreservingMap_iff]
  constructor
  · intro htp
    constructor
    · ext α
      have h0 : (Φ (B₁.elem α.1)).trace = 0 := by
        rw [htp, B₁.trace_of_ne_zero α.2]
      rw [htr_elem] at h0
      have hre : blochMatrix B₁ B₂ Φ (zeroFinSq d₂) α.1 * Real.sqrt d₂ = 0 := by
        exact_mod_cast h0
      rw [PiLp.zero_apply, blochRowVec_apply]
      exact (mul_eq_zero.mp hre).resolve_right hs₂
    · have h0 := htp (B₁.elem (zeroFinSq d₁))
      rw [htr_elem, B₁.trace_zero] at h0
      have hre : blochMatrix B₁ B₂ Φ (zeroFinSq d₂) (zeroFinSq d₁) * Real.sqrt d₂ =
          Real.sqrt d₁ := by exact_mod_cast h0
      rw [blochScalar_def, Real.sqrt_div hd₁.le]
      exact eq_div_of_mul_eq hs₂ hre
  · rintro ⟨hrow, hsc⟩ A
    conv_lhs => rw [B₁.sum_trace_smul_elem A]
    conv_rhs => rw [B₁.sum_trace_smul_elem A]
    rw [map_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    by_cases hα : α.val = 0
    · have hα_eq : α = zeroFinSq d₁ := Fin.ext hα
      subst hα_eq
      rw [htr_elem, ← blochScalar_def, hsc, B₁.trace_zero, Real.sqrt_div hd₁.le,
        div_mul_cancel₀ _ hs₂]
    · have hrow_α : blochMatrix B₁ B₂ Φ (zeroFinSq d₂) α = 0 := by
        simpa [blochRowVec_apply] using congrArg (fun v ↦ v.ofLp ⟨α, hα⟩) hrow
      rw [htr_elem, hrow_α, zero_mul, Complex.ofReal_zero, B₁.trace_of_ne_zero hα]

/-- Equal-dimension symmetric specialization: when $d_1 = d_2 = d$ and $t = s$, unitality is
equivalent to $t = 0 \wedge R_{00} = 1$, and hence to trace preservation. -/
theorem isUnitalMap_iff_bloch_of_row_eq_col {d : ℕ} [NeZero d] (B₁ B₂ : HermitianONB d)
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦ : Matrix.IsStarPreservingMap Φ)
    (hrow_col : blochRowVec B₁ B₂ Φ = blochColVec B₁ B₂ Φ) :
    IsUnitalMap Φ ↔ blochRowVec B₁ B₂ Φ = 0 ∧ blochScalar B₁ B₂ Φ = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [isUnitalMap_iff_bloch B₁ B₂ hΦ, ← hrow_col, div_self hd, Real.sqrt_one]

/-- Counterexample on $d_1 = d_2 = 2$ showing that $t = 0$ and $R_{00} = 1$ characterize trace
preservation rather than unitality: $\Phi(X) = \mathrm{Tr}(X)\,|0\rangle\langle 0|$ satisfies
$t = 0$ and $R_{00} = 1$, is trace-preserving, has $s \ne 0$, and is not unital. -/
theorem counterexample_prop43_fin_two :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      let B := hwHermitianONB 2 isHWPhase_hwPhasePlus
      Matrix.IsStarPreservingMap Φ ∧
        blochRowVec B B Φ = 0 ∧
        blochScalar B B Φ = 1 ∧
        Matrix.IsTracePreservingMap Φ ∧
        blochColVec B B Φ ≠ 0 ∧
        ¬ IsUnitalMap Φ := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ X.trace • P₀
      map_add' := fun X Y ↦ by rw [Matrix.trace_add, add_smul]
      map_smul' := fun c X ↦ by rw [Matrix.trace_smul, RingHom.id_apply, smul_assoc] }
  refine ⟨Φ, ?_⟩
  intro B
  have hP₀_herm : P₀ᴴ = P₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P₀]
  have hstar : Matrix.IsStarPreservingMap Φ := by
    intro X
    change Xᴴ.trace • P₀ = (X.trace • P₀)ᴴ
    rw [Matrix.conjTranspose_smul, hP₀_herm, Matrix.trace_conjTranspose]
  have htp : Matrix.IsTracePreservingMap Φ := by
    rw [Matrix.isTracePreservingMap_iff]
    intro X
    change (X.trace • P₀).trace = X.trace
    have htrP : P₀.trace = 1 := by
      simp [P₀, Matrix.trace]
    rw [Matrix.trace_smul, htrP, smul_eq_mul, mul_one]
  have hrow_sc : blochRowVec B B Φ = 0 ∧ blochScalar B B Φ = 1 := by
    have h := (isTracePreservingMap_iff_bloch B B hstar).mp htp
    simpa using h
  have hnot_unital : ¬ IsUnitalMap Φ := by
    rw [isUnitalMap_iff]
    intro h1
    have h11 := congr_fun₂ h1 1 1
    simp [Φ, P₀, Matrix.trace] at h11
  have hcol_ne : blochColVec B B Φ ≠ 0 := by
    intro hcol
    apply hnot_unital
    rw [isUnitalMap_iff_bloch B B hstar]
    refine ⟨hcol, ?_⟩
    simpa using hrow_sc.2
  exact ⟨hstar, hrow_sc.1, hrow_sc.2, htp, hcol_ne, hnot_unital⟩

end BlochUnitalTrace

end Papers.arxiv_2506_05097
