module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, Chang Hyunwoong, Preskella
   Mrad, "A Bayesian Framework for Symmetry Inference in Chaotic Attractors", arXiv:2510.16509
   (v1), https://arxiv.org/abs/2510.16509. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Transformation Groups and Matrix/Complex Models of $D_n$

Formalizes Appendix A (`sec:transformation_groups`) and Appendix A.1.1 (`app:dihedral`) of Ghanem,
Hyunwoong, and Mrad (`arXiv:2510.16509v1`): the subgroup one-step criterion, fundamental domains,
orthogonal matrix isometries on Euclidean space, the matrix model of $D_n$ in $O(2)$ with its
faithful group homomorphism, the complex dihedral action on $\mathbb{C}$ via
$\zeta_n = e^{2\pi i / n}$, compatibility of the matrix and complex models, and the faithful
homomorphism $D_n \to \mathrm{Isom}(\mathbb{C})$.

## Main declarations

* `Papers.«arxiv-2510.16509».subgroup_iff_mul_inv_mem`: one-step subgroup criterion.
* `Papers.«arxiv-2510.16509».IsFundamentalDomain`: coverage and minimality for a fundamental
  domain of a group action.
* `Papers.«arxiv-2510.16509».orthogonalGroup_dist_mulVec`: every orthogonal matrix in
  `Matrix.orthogonalGroup (Fin d) ℝ` acts isometrically on `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2510.16509».dihedralRotMatrix`, `Papers.«arxiv-2510.16509».dihedralReflMatrix`,
  and `Papers.«arxiv-2510.16509».dihedralMatrixHom`: matrix generators $R_k, S \in O(2)$ and the
  faithful homomorphism $D_n \to O(2)$.
* `Papers.«arxiv-2510.16509».dihedralRoot` and
  `Papers.«arxiv-2510.16509».instMulActionDihedralComplex`: primitive $n$-th root of unity
  $\zeta_n = e^{2\pi i / n}$ and the lawful `MulAction (DihedralGroup n) ℂ`.
* `Papers.«arxiv-2510.16509».dihedralMatrixHom_equiv_dihedralComplex` and
  `Papers.«arxiv-2510.16509».dihedralMatrixHom_injective`: compatibility of the $O(2)$ matrix model
  with the complex action on $\mathbb{C}$ and injectivity of $D_n \to O(2)$.
* `Papers.«arxiv-2510.16509».dihedralIsometryHom` and
  `Papers.«arxiv-2510.16509».dihedralIsometryHom_injective`: faithful homomorphism
  $D_n \to \mathrm{Isom}(\mathbb{C})$.

## Source correspondence

* Appendix A (`main.tex:320-344`): `subgroup_iff_mul_inv_mem`, `IsFundamentalDomain`,
  `orthogonalGroup_dist_mulVec`.
* Appendix A.1.1 (`main.tex:346-384`): `dihedralRotMatrix`, `dihedralReflMatrix`,
  `dihedralRotMatrix_one_pow`, `dihedralRotMatrix_one_pow_n`, `dihedralReflMatrix_sq`,
  `dihedralReflMatrix_mul_rot_mul_refl`, `dihedralMatrixHom`,
  `dihedralMatrixHom_equiv_dihedralComplex`, `dihedralMatrixHom_injective`, `dihedralRoot`,
  `instMulActionDihedralComplex`, `dihedralComplex_faithful`, `dihedralIsometryHom`,
  `dihedralIsometryHom_injective`.
-/

public section

namespace Papers.arxiv_2510_16509

open scoped Matrix Real ComplexConjugate

/-! ### Appendix A: Subgroup Criterion, Fundamental Domains, and Orthogonal Isometries -/

section GeneralTransformationGroups

/-- One-step subgroup test: a nonempty subset `S` of a group `G` is the carrier of a subgroup if
and only if `a * b⁻¹ ∈ S` for all `a, b ∈ S`. -/
theorem subgroup_iff_mul_inv_mem {G : Type*} [Group G] {S : Set G} (hne : S.Nonempty) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔ ∀ a ∈ S, ∀ b ∈ S, a * b⁻¹ ∈ S := by
  constructor
  · rintro ⟨H, rfl⟩ a ha b hb
    exact H.mul_mem ha (H.inv_mem hb)
  · intro hclosed
    obtain ⟨x₀, hx₀⟩ := hne
    have hone : (1 : G) ∈ S := by
      simpa using hclosed x₀ hx₀ x₀ hx₀
    have hinv : ∀ a ∈ S, a⁻¹ ∈ S := fun a ha ↦ by
      simpa using hclosed 1 hone a ha
    refine ⟨{ carrier := S
              one_mem' := hone
              mul_mem' := fun {a b} ha hb ↦ by
                simpa using hclosed a ha b⁻¹ (hinv b hb)
              inv_mem' := fun {a} ha ↦ hinv a ha }, rfl⟩

/-- A subset `D ⊆ E` is a fundamental domain for a group action of `G` on `E` if every point of
`E` lies in `G • D` (coverage) and each `d ∈ D` has trivial stabilizer (minimality). -/
def IsFundamentalDomain {G E : Type*} [Group G] [MulAction G E] (D : Set E) : Prop :=
  (∀ x : E, ∃ g : G, ∃ d ∈ D, x = g • d) ∧
    (∀ d ∈ D, ∀ g : G, g • d = d ↔ g = 1)

theorem isFundamentalDomain_def {G E : Type*} [Group G] [MulAction G E] (D : Set E) :
    IsFundamentalDomain (G := G) D ↔
      (∀ x : E, ∃ g : G, ∃ d ∈ D, x = g • d) ∧
        (∀ d ∈ D, ∀ g : G, g • d = d ↔ g = 1) := by
  unfold IsFundamentalDomain
  rfl

/-- Every orthogonal matrix `A ∈ O(d)` acts isometrically on `EuclideanSpace ℝ (Fin d)`. -/
theorem orthogonalGroup_dist_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (WithLp.toLp 2 (A *ᵥ x.ofLp)) (WithLp.toLp 2 (A *ᵥ y.ofLp)) = dist x y := by
  rw [Matrix.mem_orthogonalGroup_iff] at hA
  have hAtA : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  have hnorm_sq : ∀ w : Fin d → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    intro w
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hdot1 : ∑ i : Fin d, (A *ᵥ w) i ^ 2 = (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := by
      simp [dotProduct, sq]
    have hdot2 : ∑ i : Fin d, w i ^ 2 = w ⬝ᵥ w := by
      simp [dotProduct, sq]
    rw [hdot1, hdot2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : WithLp.toLp 2 (A *ᵥ x.ofLp) - WithLp.toLp 2 (A *ᵥ y.ofLp) =
      WithLp.toLp 2 (A *ᵥ (x.ofLp - y.ofLp)) := by
    ext i
    simp [Matrix.mulVec_sub]
  rw [hsub]
  have hsq : ‖WithLp.toLp 2 (A *ᵥ (x.ofLp - y.ofLp))‖ ^ 2 = ‖x - y‖ ^ 2 :=
    hnorm_sq (x.ofLp - y.ofLp)
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ (x.ofLp - y.ofLp))), norm_nonneg (x - y)]

end GeneralTransformationGroups

/-! ### Appendix A.1.1: Matrix and Complex Models of the Dihedral Group $D_n$ -/

section DihedralModels

/-- The rotation matrix $R_k = \begin{pmatrix} \cos(2\pi k/n) & -\sin(2\pi k/n) \\
\sin(2\pi k/n) & \cos(2\pi k/n) \end{pmatrix}$ in $O(2)$. -/
noncomputable def dihedralRotMatrix (n : ℕ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
    if i = 0 then
      if j = 0 then Real.cos θ else -Real.sin θ
    else
      if j = 0 then Real.sin θ else Real.cos θ

/-- The reflection matrix $S = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \in O(2)$
across the $x$-axis. -/
def dihedralReflMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (1 : ℝ) else -1) else 0

/-- Each rotation matrix $R_k$ belongs to the orthogonal group $O(2)$. -/
theorem dihedralRotMatrix_mem_orthogonalGroup (n : ℕ) (k : ℤ) :
    dihedralRotMatrix n k ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedralRotMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← sq] <;> ring

/-- The reflection matrix $S$ belongs to the orthogonal group $O(2)$. -/
theorem dihedralReflMatrix_mem_orthogonalGroup :
    dihedralReflMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedralReflMatrix, Matrix.mul_apply]

/-- The zero rotation matrix $R_0$ is the identity matrix. -/
@[simp]
theorem dihedralRotMatrix_zero (n : ℕ) : dihedralRotMatrix n 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dihedralRotMatrix]

/-- Multiplication of dihedral rotation matrices adds angles: $R_{k_1} R_{k_2} = R_{k_1 + k_2}$. -/
theorem dihedralRotMatrix_mul (n : ℕ) (k₁ k₂ : ℤ) :
    dihedralRotMatrix n k₁ * dihedralRotMatrix n k₂ = dihedralRotMatrix n (k₁ + k₂) := by
  have hadd :
      2 * Real.pi * ((k₁ + k₂ : ℤ) : ℝ) / (n : ℝ) =
        2 * Real.pi * (k₁ : ℝ) / (n : ℝ) + 2 * Real.pi * (k₂ : ℝ) / (n : ℝ) := by
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [dihedralRotMatrix, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, hadd,
      Real.cos_add, Real.sin_add]; simp) <;> ring

/-- Powers of the rotation generator satisfy $R_1^k = R_k$. -/
theorem dihedralRotMatrix_one_pow (n : ℕ) (k : ℕ) :
    dihedralRotMatrix n 1 ^ k = dihedralRotMatrix n k := by
  induction k with
  | zero =>
    simp [dihedralRotMatrix_zero]
  | succ k ih =>
    rw [pow_succ, ih, dihedralRotMatrix_mul]
    push_cast
    rfl

/-- The rotation generator has order dividing $n$: $R_1^n = I$ for $n \neq 0$. -/
theorem dihedralRotMatrix_one_pow_n (n : ℕ) [NeZero n] :
    dihedralRotMatrix n 1 ^ n = 1 := by
  rw [dihedralRotMatrix_one_pow]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hangle : 2 * Real.pi * ((n : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi := by
    field_simp [hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedralRotMatrix, hangle, Real.cos_two_pi, Real.sin_two_pi]

/-- The reflection matrix is an involution: $S^2 = I$. -/
theorem dihedralReflMatrix_sq : dihedralReflMatrix ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedralReflMatrix, Matrix.mul_apply]

/-- The defining dihedral matrix relation $S R_k S = R_{-k}$. -/
theorem dihedralReflMatrix_mul_rot_mul_refl (n : ℕ) (k : ℤ) :
    dihedralReflMatrix * dihedralRotMatrix n k * dihedralReflMatrix = dihedralRotMatrix n (-k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dihedralReflMatrix, dihedralRotMatrix, Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      Real.cos_neg, Real.sin_neg]

private lemma dihedralRotMatrix_add_mul_n (n : ℕ) [NeZero n] (k m : ℤ) :
    dihedralRotMatrix n (k + m * (n : ℤ)) = dihedralRotMatrix n k := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hangle :
      2 * Real.pi * ((k + m * (n : ℤ) : ℤ) : ℝ) / (n : ℝ) =
        2 * Real.pi * (k : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hn]
  ext i j
  simp only [dihedralRotMatrix, Matrix.of_apply, hangle,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma dihedralRotMatrix_zmod_add (n : ℕ) [NeZero n] (i j : ZMod n) :
    dihedralRotMatrix n ((i + j).val : ℤ) =
      dihedralRotMatrix n (i.val : ℤ) * dihedralRotMatrix n (j.val : ℤ) := by
  rw [dihedralRotMatrix_mul]
  have hdvd : (n : ℤ) ∣ (((i + j).val : ℤ) - ((i.val : ℤ) + (j.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨m, hm⟩ := hdvd
  have heq : ((i + j).val : ℤ) = ((i.val : ℤ) + (j.val : ℤ)) + m * (n : ℤ) := by linarith
  rw [heq, dihedralRotMatrix_add_mul_n]

private lemma dihedralRotMatrix_zmod_sub (n : ℕ) [NeZero n] (i j : ZMod n) :
    dihedralRotMatrix n ((j - i).val : ℤ) =
      dihedralRotMatrix n (-(i.val : ℤ)) * dihedralRotMatrix n (j.val : ℤ) := by
  rw [dihedralRotMatrix_mul]
  have hdvd : (n : ℤ) ∣ (((j - i).val : ℤ) - (-(i.val : ℤ) + (j.val : ℤ))) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
    ring
  obtain ⟨m, hm⟩ := hdvd
  have heq : ((j - i).val : ℤ) = (-(i.val : ℤ) + (j.val : ℤ)) + m * (n : ℤ) := by linarith
  rw [heq, dihedralRotMatrix_add_mul_n]

/-- The matrix representation homomorphism $D_n \to O(2)$ sending `r k` to $R_k$ and `sr k` to
$S R_k$. -/
noncomputable def dihedralMatrixHom (n : ℕ) [NeZero n] :
    DihedralGroup n →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun
    | .r k => ⟨dihedralRotMatrix n k.val, dihedralRotMatrix_mem_orthogonalGroup n k.val⟩
    | .sr k =>
      ⟨dihedralReflMatrix * dihedralRotMatrix n k.val,
        Submonoid.mul_mem _ dihedralReflMatrix_mem_orthogonalGroup
          (dihedralRotMatrix_mem_orthogonalGroup n k.val)⟩
  map_one' := by
    apply Subtype.ext
    change dihedralRotMatrix n (0 : ZMod n).val = 1
    simp [dihedralRotMatrix_zero]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have hSS : dihedralReflMatrix * dihedralReflMatrix = 1 := by
      simpa [sq] using dihedralReflMatrix_sq
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j =>
        rw [DihedralGroup.r_mul_r]
        exact dihedralRotMatrix_zmod_add n i j
      | sr j =>
        rw [DihedralGroup.r_mul_sr]
        change dihedralReflMatrix * dihedralRotMatrix n ((j - i).val : ℤ) =
          dihedralRotMatrix n (i.val : ℤ) * (dihedralReflMatrix * dihedralRotMatrix n (j.val : ℤ))
        rw [dihedralRotMatrix_zmod_sub, ← dihedralReflMatrix_mul_rot_mul_refl]
        calc
          dihedralReflMatrix *
              (dihedralReflMatrix * dihedralRotMatrix n (i.val : ℤ) * dihedralReflMatrix *
                dihedralRotMatrix n (j.val : ℤ))
              = (dihedralReflMatrix * dihedralReflMatrix) * dihedralRotMatrix n (i.val : ℤ) *
                  dihedralReflMatrix * dihedralRotMatrix n (j.val : ℤ) := by
                simp only [Matrix.mul_assoc]
          _ = dihedralRotMatrix n (i.val : ℤ) *
                (dihedralReflMatrix * dihedralRotMatrix n (j.val : ℤ)) := by
                rw [hSS, Matrix.one_mul, Matrix.mul_assoc]
    | sr i =>
      cases g₂ with
      | r j =>
        rw [DihedralGroup.sr_mul_r]
        change dihedralReflMatrix * dihedralRotMatrix n ((i + j).val : ℤ) =
          (dihedralReflMatrix * dihedralRotMatrix n (i.val : ℤ)) *
            dihedralRotMatrix n (j.val : ℤ)
        rw [dihedralRotMatrix_zmod_add, Matrix.mul_assoc]
      | sr j =>
        rw [DihedralGroup.sr_mul_sr]
        change dihedralRotMatrix n ((j - i).val : ℤ) =
          (dihedralReflMatrix * dihedralRotMatrix n (i.val : ℤ)) *
            (dihedralReflMatrix * dihedralRotMatrix n (j.val : ℤ))
        rw [dihedralRotMatrix_zmod_sub, ← dihedralReflMatrix_mul_rot_mul_refl]
        simp only [Matrix.mul_assoc]

@[simp]
theorem dihedralMatrixHom_r (n : ℕ) [NeZero n] (k : ZMod n) :
    ((dihedralMatrixHom n (.r k) : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = dihedralRotMatrix n k.val := by
  rfl

@[simp]
theorem dihedralMatrixHom_sr (n : ℕ) [NeZero n] (k : ZMod n) :
    ((dihedralMatrixHom n (.sr k) : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = dihedralReflMatrix * dihedralRotMatrix n k.val := by
  rfl

/-- The primitive $n$-th root of unity $\zeta_n := \exp(2\pi i / n)$. -/
noncomputable def dihedralRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem dihedralRoot_def (n : ℕ) :
    dihedralRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
  unfold dihedralRoot
  rfl

@[simp]
theorem norm_dihedralRoot (n : ℕ) : ‖dihedralRoot n‖ = 1 := by
  unfold dihedralRoot
  have hre : (2 * Real.pi * Complex.I / (n : ℂ)).re = 0 := by
    rw [div_eq_mul_inv, Complex.mul_re]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

theorem dihedralRoot_ne_zero (n : ℕ) : dihedralRoot n ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem star_dihedralRoot (n : ℕ) : star (dihedralRoot n) = (dihedralRoot n)⁻¹ := by
  have hnorm : Complex.normSq (dihedralRoot n) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_dihedralRoot, one_pow]
  rw [Complex.inv_def, hnorm]
  simp

@[simp]
theorem dihedralRoot_pow_nat (n : ℕ) [NeZero n] : dihedralRoot n ^ n = 1 := by
  unfold dihedralRoot
  rw [← Complex.exp_nat_mul]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmul : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hn]
  rw [hmul, Complex.exp_two_pi_mul_I]

private lemma dihedralRoot_pow_zmod_add (n : ℕ) (i j : ZMod n) :
    dihedralRoot n ^ (i + j).val = dihedralRoot n ^ i.val * dihedralRoot n ^ j.val := by
  cases n with
  | zero =>
    have h0 : dihedralRoot 0 = 1 := by simp [dihedralRoot]
    simp [h0]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod (i.val + j.val) (m + 1)
    calc dihedralRoot (m + 1) ^ ((i.val + j.val) % (m + 1))
        = dihedralRoot (m + 1) ^ ((m + 1) * ((i.val + j.val) / (m + 1)) +
            (i.val + j.val) % (m + 1)) := by
          rw [pow_add, pow_mul, dihedralRoot_pow_nat, one_pow, one_mul]
      _ = dihedralRoot (m + 1) ^ (i.val + j.val) := by rw [hdiv]

private lemma dihedralRoot_pow_zmod_sub (n : ℕ) (i j : ZMod n) :
    dihedralRoot n ^ (j - i).val = dihedralRoot n ^ j.val * (dihedralRoot n)⁻¹ ^ i.val := by
  have h1 := dihedralRoot_pow_zmod_add n (j - i) i
  rw [sub_add_cancel] at h1
  rw [h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (dihedralRoot_ne_zero n)), mul_one]

/-- The action map of `DihedralGroup n` on `ℂ`: rotations act by `z ↦ ζ_n^k z` and reflections
`sr k = sr 0 * r k` act by `z ↦ ζ_n^{-k} \overline{z}`. -/
noncomputable def dihedralComplexMap (n : ℕ) : DihedralGroup n → ℂ → ℂ
  | .r k, z => dihedralRoot n ^ k.val * z
  | .sr k, z => (dihedralRoot n)⁻¹ ^ k.val * star z

/-- Lawful `MulAction` of `DihedralGroup n` on `ℂ` via `dihedralComplexMap n`. -/
noncomputable scoped instance instMulActionDihedralComplex (n : ℕ) :
    MulAction (DihedralGroup n) ℂ where
  smul := dihedralComplexMap n
  one_smul z := by
    change dihedralComplexMap n (.r 0) z = z
    simp [dihedralComplexMap]
  mul_smul g₁ g₂ z := by
    change dihedralComplexMap n (g₁ * g₂) z =
      dihedralComplexMap n g₁ (dihedralComplexMap n g₂ z)
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j =>
        rw [DihedralGroup.r_mul_r]
        simp only [dihedralComplexMap, dihedralRoot_pow_zmod_add, mul_assoc]
      | sr j =>
        rw [DihedralGroup.r_mul_sr]
        simp only [dihedralComplexMap]
        rw [inv_pow, dihedralRoot_pow_zmod_sub, mul_inv, inv_pow, inv_inv]
        ring
    | sr i =>
      cases g₂ with
      | r j =>
        rw [DihedralGroup.sr_mul_r]
        simp only [dihedralComplexMap, star_mul', star_pow, star_dihedralRoot,
          dihedralRoot_pow_zmod_add, inv_pow, mul_inv]
        ring
      | sr j =>
        rw [DihedralGroup.sr_mul_sr]
        simp only [dihedralComplexMap, star_mul', star_pow, star_inv₀, star_dihedralRoot,
          inv_inv, star_star]
        rw [dihedralRoot_pow_zmod_sub]
        ring

@[simp]
theorem dihedralComplex_r_smul (n : ℕ) (k : ZMod n) (z : ℂ) :
    (DihedralGroup.r k : DihedralGroup n) • z = dihedralRoot n ^ k.val * z := by
  change dihedralComplexMap n (.r k) z = _
  rfl

@[simp]
theorem dihedralComplex_sr_smul (n : ℕ) (k : ZMod n) (z : ℂ) :
    (DihedralGroup.sr k : DihedralGroup n) • z = (dihedralRoot n)⁻¹ ^ k.val * star z := by
  change dihedralComplexMap n (.sr k) z = _
  rfl

/-- Applying `r k * sr 0` yields the reflection formula `s_k z = ζ_n^k \overline{z}`. -/
theorem dihedralComplex_r_mul_sr0_smul (n : ℕ) (k : ZMod n) (z : ℂ) :
    (DihedralGroup.r k * DihedralGroup.sr 0 : DihedralGroup n) • z =
      dihedralRoot n ^ k.val * star z := by
  rw [mul_smul]
  simp

/-- For `n ≠ 0`, `ζ_n^k = 1` if and only if `k = 0` in `ZMod n`. -/
theorem dihedralRoot_pow_eq_one_iff {n : ℕ} [NeZero n] {k : ZMod n} :
    dihedralRoot n ^ k.val = 1 ↔ k = 0 := by
  constructor
  · intro hk
    unfold dihedralRoot at hk
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hk
    obtain ⟨m, hm⟩ := hk
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (k.val : ℂ) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : (k.val : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) * (n : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := congrArg (· * (n : ℂ)) hm
      have h2 : (k.val : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) * (n : ℂ) =
          (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn]
      rw [h2] at h1
      rw [h1]
      ring
    have hkm : (k.val : ℤ) = m * (n : ℤ) := by
      have hc : (k.val : ℂ) = (m : ℂ) * (n : ℂ) := mul_right_cancel₀ h2pi hmul
      exact_mod_cast hc
    have hdvd : (n : ℤ) ∣ (k.val : ℤ) := ⟨m, by linarith⟩
    rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
    exact Int.ofNat_dvd.mp hdvd
  · rintro rfl
    simp

/-- For `n ≠ 0`, `DihedralGroup n` acts faithfully on `ℂ`. -/
theorem dihedralComplex_faithful {n : ℕ} [NeZero n] {g : DihedralGroup n}
    (hg : ∀ z : ℂ, g • z = z) :
    g = 1 := by
  cases g with
  | r k =>
    have h1 := hg 1
    simp only [dihedralComplex_r_smul, mul_one] at h1
    rw [dihedralRoot_pow_eq_one_iff.mp h1, DihedralGroup.r_zero]
  | sr k =>
    have h1 := hg 1
    have hI := hg Complex.I
    simp only [dihedralComplex_sr_smul, star_one, mul_one, Complex.star_def,
      Complex.conj_I, mul_neg] at h1 hI
    rw [h1, one_mul] at hI
    have h2I : (2 : ℂ) * Complex.I = 0 := by
      have : -Complex.I = Complex.I := hI
      linear_combination -this
    exact absurd h2I (mul_ne_zero two_ne_zero Complex.I_ne_zero)

private lemma dihedralRoot_pow_re_im (n : ℕ) (k : ZMod n) :
    (dihedralRoot n ^ k.val).re = Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) ∧
      (dihedralRoot n ^ k.val).im = Real.sin (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  have hexp :
      dihedralRoot n ^ k.val =
        Complex.exp (((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [dihedralRoot_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- Compatibility between the $O(2)$ matrix model and the complex action on $\mathbb{C}$ under the
identification $z \leftrightarrow (\mathrm{Re}\, z, \mathrm{Im}\, z)$. -/
theorem dihedralMatrixHom_equiv_dihedralComplex (n : ℕ) [NeZero n] (g : DihedralGroup n)
    (z : ℂ) :
    ((dihedralMatrixHom n g : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![z.re, z.im] = ![(g • z).re, (g • z).im] := by
  have hrot : ∀ k : ZMod n,
      dihedralRotMatrix n k.val *ᵥ ![z.re, z.im] =
        ![((DihedralGroup.r k : DihedralGroup n) • z).re,
          ((DihedralGroup.r k : DihedralGroup n) • z).im] := by
    intro k
    obtain ⟨hre, him⟩ := dihedralRoot_pow_re_im n k
    ext i
    fin_cases i <;>
      simp [dihedralRotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        dihedralComplex_r_smul, Complex.mul_re, Complex.mul_im, hre, him] <;> ring
  cases g with
  | r k =>
    simpa [dihedralMatrixHom_r] using hrot k
  | sr k =>
    have hsr :
        (DihedralGroup.sr k : DihedralGroup n) • z =
          star ((DihedralGroup.r k : DihedralGroup n) • z) := by
      rw [dihedralComplex_sr_smul, dihedralComplex_r_smul, star_mul', star_pow,
        star_dihedralRoot, mul_comm]
    rw [dihedralMatrixHom_sr, ← Matrix.mulVec_mulVec, hrot k, hsr]
    set w : ℂ := (DihedralGroup.r k : DihedralGroup n) • z
    ext i
    fin_cases i <;> simp [dihedralReflMatrix, Matrix.mulVec, dotProduct]

/-- For `n ≠ 0`, the matrix homomorphism `dihedralMatrixHom n : DihedralGroup n →* O(2)` is
injective. -/
theorem dihedralMatrixHom_injective (n : ℕ) [NeZero n] :
    Function.Injective (dihedralMatrixHom n) := by
  intro g₁ g₂ h
  have h1 : dihedralMatrixHom n (g₂⁻¹ * g₁) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hact : ∀ z : ℂ, (g₂⁻¹ * g₁) • z = z := by
    intro z
    have hvec := dihedralMatrixHom_equiv_dihedralComplex n (g₂⁻¹ * g₁) z
    rw [h1] at hvec
    have h0 := congrFun hvec 0
    have h1' := congrFun hvec 1
    simp only [Submonoid.coe_one, Matrix.one_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1'
    exact Complex.ext h0.symm h1'.symm
  have hmul := dihedralComplex_faithful hact
  exact eq_of_inv_mul_eq_one hmul |>.symm

/-- Every element of `DihedralGroup n` preserves the Euclidean norm on `ℂ`. -/
@[simp]
theorem dihedralComplex_norm_smul (n : ℕ) (g : DihedralGroup n) (z : ℂ) :
    ‖g • z‖ = ‖z‖ := by
  cases g with
  | r k =>
    simp [norm_dihedralRoot]
  | sr k =>
    simp [norm_inv, norm_dihedralRoot]

/-- `DihedralGroup n` acts on `ℂ` by Euclidean isometries. -/
theorem dihedralComplex_dist_smul (n : ℕ) (g : DihedralGroup n) (x y : ℂ) :
    dist (g • x) (g • y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : g • x - g • y = g • (x - y) := by
    cases g <;> simp [mul_sub]
  rw [hsub, dihedralComplex_norm_smul]

/-- The group homomorphism $D_n \to \mathrm{Isom}(\mathbb{C})$ realizing the complex dihedral
action by Euclidean isometries. -/
noncomputable def dihedralIsometryHom (n : ℕ) : DihedralGroup n →* (ℂ ≃ᵢ ℂ) where
  toFun g :=
    { toFun := fun z ↦ g • z
      invFun := fun z ↦ g⁻¹ • z
      left_inv := inv_smul_smul g
      right_inv := smul_inv_smul g
      isometry_toFun := Isometry.of_dist_eq (dihedralComplex_dist_smul n g) }
  map_one' := by
    ext z
    exact one_smul (DihedralGroup n) z
  map_mul' g₁ g₂ := by
    ext z
    exact mul_smul g₁ g₂ z

@[simp]
theorem dihedralIsometryHom_apply (n : ℕ) (g : DihedralGroup n) (z : ℂ) :
    dihedralIsometryHom n g z = g • z := by
  rfl

/-- For `n ≠ 0`, the isometry homomorphism `dihedralIsometryHom n : DihedralGroup n →* (ℂ ≃ᵢ ℂ)`
is injective. -/
theorem dihedralIsometryHom_injective (n : ℕ) [NeZero n] :
    Function.Injective (dihedralIsometryHom n) := by
  intro g₁ g₂ h
  have h1 : dihedralIsometryHom n (g₂⁻¹ * g₁) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hact : ∀ z : ℂ, (g₂⁻¹ * g₁) • z = z := by
    intro z
    have hz := congrArg (fun f : ℂ ≃ᵢ ℂ ↦ f z) h1
    rw [dihedralIsometryHom_apply] at hz
    exact hz
  exact eq_of_inv_mul_eq_one (dihedralComplex_faithful hact) |>.symm

end DihedralModels

end Papers.arxiv_2510_16509
