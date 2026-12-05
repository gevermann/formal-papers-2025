module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Oubba, "Local superderivation and
   super-biderivation on generalized quaternion algebra", arXiv:2511.12555,
   https://arxiv.org/abs/2511.12555v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_12555/README.md.
-/

public import Papers.arxiv_2511_12555.Superderivations
public import Mathlib.Algebra.Order.Star.Rat

/-!
# Local Superderivations of Generalized Quaternion Algebras

This module formalizes Section 3 (Definition 3.1, Theorem 3.1, and Theorem 3.2) of
`arXiv:2511.12555`:

1. Definition of a homogeneous local superderivation $\Delta$ of degree $\gamma \in \mathbb{Z}_2$
   on a $\mathbb{Z}_2$-graded algebra $(A, \mathcal{A})$: for every $x \in A$, there exists a
   superderivation $d_x$ of degree $\gamma$ satisfying $\Delta(x) = d_x(x)$.
2. **Theorem 3.1**: Every local superderivation of degree $0$ on
   $\mathcal{H}^{a,b}$ over a commutative ring $R$ with $2, a, b \in R^\times$ is a
   superderivation of degree $0$.
3. **Theorem 3.2**: Every local superderivation of degree $1$ on
   $\mathcal{H}^{a,b}$ over $R$ is a superderivation of degree $1$.
4. Explicit non-degenerate witness constructions on $\mathcal{H}^{2,3}(\mathbb{Q})$ verifying that
   non-trivial local superderivations of degrees $0$ and $1$ exist.

## Main declarations

- `IsLocalSuperderivation`: definition of a local superderivation of degree $\gamma$.
- `thm_3_1_matrix_of_isLocalSuperderivation_zero`,
  `thm_3_1_isSuperderivation_zero_of_isLocalSuperderivation`,
  `isLocalSuperderivation_zero_iff_isSuperderivation`: Theorem 3.1.
- `thm_3_2_matrix_of_isLocalSuperderivation_one`,
  `thm_3_2_isSuperderivation_one_of_isLocalSuperderivation`,
  `isLocalSuperderivation_one_iff_isSuperderivation`: Theorem 3.2.

## Source correspondence

- `main.tex`: Definition 3.1 (lines 291–294),
  Theorem 3.1 (`\label{th1}`, lines 295–381), and Theorem 3.2 (`\label{th2}`, lines 382–387).

## Formalization Notes

- Definition 3.1 in `main.tex` (lines 292–293) contains a minor
  editorial typo printing the domain of $\Delta$ as $\mathcal{H}^{a,b} \times \mathcal{H}^{a,b}$
  and writing $d_u(x)$ instead of $\mathcal{H}^{a,b} \to \mathcal{H}^{a,b}$ and $d_x(x)$;
  Theorem 3.1 (line 299) uses the intended unary linear map $\Delta : \mathcal{H}^{a,b} \to
  \mathcal{H}^{a,b}$ with $\Delta(x) = d_x(x)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_12555

open Superalgebra Matrix

/-! ### Definition 3.1: Local superderivations of degree $\gamma \in \mathbb{Z}_2$ -/

section LocalSuperderivationDef

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A)

/-- **Definition 3.1**: An $R$-linear endomorphism $\Delta : A \to_R A$ is a *local
superderivation* of degree $\gamma \in \mathbb{Z}_2$ if for every $x \in A$ there exists a
superderivation $d_x$ of degree $\gamma$ such that $\Delta(x) = d_x(x)$. -/
def IsLocalSuperderivation (γ : ZMod 2) (Δ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ d : A →ₗ[R] A, IsSuperderivation 𝒜 γ d ∧ Δ x = d x

/-- Definitional unfolding of `IsLocalSuperderivation 𝒜 γ Δ`. -/
theorem isLocalSuperderivation_def (γ : ZMod 2) (Δ : A →ₗ[R] A) :
    IsLocalSuperderivation 𝒜 γ Δ =
      (∀ x : A, ∃ d : A →ₗ[R] A, IsSuperderivation 𝒜 γ d ∧ Δ x = d x) := by rfl

/-- Characterization of `IsLocalSuperderivation 𝒜 γ Δ`. -/
@[simp, grind =] theorem isLocalSuperderivation_iff {γ : ZMod 2} {Δ : A →ₗ[R] A} :
    IsLocalSuperderivation 𝒜 γ Δ ↔
      ∀ x : A, ∃ d : A →ₗ[R] A, IsSuperderivation 𝒜 γ d ∧ Δ x = d x := Iff.rfl

/-- Every superderivation of degree $\gamma$ is a local superderivation of degree $\gamma$. -/
theorem IsSuperderivation.isLocalSuperderivation {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2}
    {D : A →ₗ[R] A} (hD : IsSuperderivation 𝒜 γ D) :
    IsLocalSuperderivation 𝒜 γ D :=
  fun _ ↦ ⟨D, hD, rfl⟩

/-- The zero linear map is a local superderivation of every degree $\gamma \in \mathbb{Z}_2$. -/
theorem isLocalSuperderivation_zero (γ : ZMod 2) :
    IsLocalSuperderivation 𝒜 γ (0 : A →ₗ[R] A) :=
  IsSuperderivation.isLocalSuperderivation (isSuperderivation_zero 𝒜 γ)

/-- Scalar multiples of a local superderivation of degree $\gamma$ are local superderivations of
degree $\gamma$. -/
theorem IsLocalSuperderivation.smul {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2}
    {Δ : A →ₗ[R] A} (hΔ : IsLocalSuperderivation 𝒜 γ Δ) (r : R) :
    IsLocalSuperderivation 𝒜 γ (r • Δ) := by
  intro x
  rcases hΔ x with ⟨d, hd, hdx⟩
  exact ⟨r • d, hd.smul r, by simp [hdx]⟩

end LocalSuperderivationDef

/-! ### Theorem 3.1: Local superderivations of degree $0$ on $\mathcal{H}^{a,b}$ -/

section DegreeZeroLocal

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

private lemma local_zero_eval_formula {Δ : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hΔ : IsLocalSuperderivation (quatGrading R a b) 0 Δ) (x : GenQuat R a b) :
    ∃ lam : R,
      Δ x = (-(a : R) * lam * x.imK) • qj R a b + (lam * x.imJ) • qk R a b := by
  rcases hΔ x with ⟨d, hd, hdx⟩
  rcases isSuperderivation_zero_basis hd with ⟨lam, h1, hi, hj, hk⟩
  refine ⟨lam, ?_⟩
  rw [hdx]
  conv_lhs => rw [genQuat_eq_sum x]
  simp only [map_add, map_smul, h1, hi, hj, hk, smul_zero, zero_add, smul_smul]
  rw [mul_comm x.imJ lam, mul_comm x.imK (-(a : R) * lam), add_comm]

/-- Matrix form of a local superderivation of degree $0$ on $\mathcal{H}^{a,b}$: evaluating on
the basis $\{1, i, j, k\}$ and on $j + k$ forces $\lambda^j = \lambda^k$. -/
theorem thm_3_1_matrix_of_isLocalSuperderivation_zero
    {Δ : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hΔ : IsLocalSuperderivation (quatGrading R a b) 0 Δ) :
    ∃ lam : R, toQuatMatrix R a b Δ = evenSuperderivationMatrix R a b lam := by
  rcases local_zero_eval_formula hΔ 1 with ⟨_, h0⟩
  rcases local_zero_eval_formula hΔ (qi R a b) with ⟨_, h1⟩
  rcases local_zero_eval_formula hΔ (qj R a b) with ⟨lamJ, h2⟩
  rcases local_zero_eval_formula hΔ (qk R a b) with ⟨lamK, h3⟩
  rcases local_zero_eval_formula hΔ (qj R a b + qk R a b) with ⟨lamJK, h23⟩
  have h0' : Δ 1 = 0 := by simpa using h0
  have h1' : Δ (qi R a b) = 0 := by simpa using h1
  have h2' : Δ (qj R a b) = lamJ • qk R a b := by simpa using h2
  have h3' : Δ (qk R a b) = (-(a : R) * lamK) • qj R a b := by simpa using h3
  have h23' : Δ (qj R a b + qk R a b) =
      (-(a : R) * lamJK) • qj R a b + lamJK • qk R a b := by simpa using h23
  have hlin : Δ (qj R a b + qk R a b) =
      (-(a : R) * lamK) • qj R a b + lamJ • qk R a b := by
    rw [map_add, h2', h3', add_comm]
  have hlamJ : lamJK = lamJ := by
    have hk := congrArg QuaternionAlgebra.imK (h23'.symm.trans hlin)
    simpa using hk
  have hlamK : lamJK = lamK := by
    have hj := congrArg QuaternionAlgebra.imJ (h23'.symm.trans hlin)
    have ha_eq : -(a : R) * lamJK = -(a : R) * lamK := by simpa using hj
    calc
      lamJK = ((a⁻¹ : Rˣ) : R) * ((a : R) * lamJK) := by simp
      _ = -((a⁻¹ : Rˣ) : R) * (-(a : R) * lamJK) := by ring
      _ = -((a⁻¹ : Rˣ) : R) * (-(a : R) * lamK) := by rw [ha_eq]
      _ = (((a⁻¹ : Rˣ) : R) * (a : R)) * lamK := by ring
      _ = lamK := by simp
  have hlam_eq : lamK = lamJ := hlamK.symm.trans hlamJ
  refine ⟨lamJ, ?_⟩
  ext p q
  rw [toQuatMatrix_apply, evenSuperderivationMatrix_apply]
  fin_cases q <;> dsimp only
  · rw [show quatBasis R a b ⟨0, _⟩ = 1 from quatBasis_zero, h0']; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨1, _⟩ = qi R a b from quatBasis_one, h1']; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨2, _⟩ = qj R a b from quatBasis_two, h2']; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨3, _⟩ = qk R a b from quatBasis_three, h3', hlam_eq]
    fin_cases p <;> simp

/-- **Theorem 3.1**: Every local superderivation of degree $0$ on
$\mathcal{H}^{a,b}$ is a superderivation of degree $0$. -/
theorem thm_3_1_isSuperderivation_zero_of_isLocalSuperderivation
    {Δ : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hΔ : IsLocalSuperderivation (quatGrading R a b) 0 Δ) :
    IsSuperderivation (quatGrading R a b) 0 Δ := by
  rcases thm_3_1_matrix_of_isLocalSuperderivation_zero hΔ with ⟨lam, hM⟩
  have hreal := isSuperderivation_zero_inner_realization (a := a) (b := b) lam
  have heq : Δ = innerSuperderivation (quatGrading R a b) 0 ((⅟(2 : R) * lam) • qi R a b) :=
    (toQuatMatrix R a b).injective (hM.trans hreal.2.symm)
  rw [heq]
  exact hreal.1

/-- Equivalence of local superderivations and superderivations of degree $0$ on
$\mathcal{H}^{a,b}$. -/
theorem isLocalSuperderivation_zero_iff_isSuperderivation
    {Δ : GenQuat R a b →ₗ[R] GenQuat R a b} :
    IsLocalSuperderivation (quatGrading R a b) 0 Δ ↔
      IsSuperderivation (quatGrading R a b) 0 Δ :=
  ⟨thm_3_1_isSuperderivation_zero_of_isLocalSuperderivation,
    IsSuperderivation.isLocalSuperderivation⟩

end DegreeZeroLocal

/-! ### Theorem 3.2: Local superderivations of degree $1$ on $\mathcal{H}^{a,b}$ -/

section DegreeOneLocal

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

private lemma local_one_eval_formula {Δ : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hΔ : IsLocalSuperderivation (quatGrading R a b) 1 Δ) (x : GenQuat R a b) :
    ∃ mu nu : R,
      Δ x = (mu * x.imJ + nu * x.imK) • (1 : GenQuat R a b) +
        (-((b⁻¹ : Rˣ) : R) * nu * x.imI) • qj R a b +
        (((b⁻¹ : Rˣ) : R) * mu * x.imI) • qk R a b := by
  rcases hΔ x with ⟨d, hd, hdx⟩
  rcases isSuperderivation_one_basis hd with ⟨mu, nu, h1, hi, hj, hk⟩
  refine ⟨mu, nu, ?_⟩
  rw [hdx]
  conv_lhs => rw [genQuat_eq_sum x]
  simp only [map_add, map_smul, h1, hi, hj, hk, smul_zero, zero_add, smul_add, smul_smul]
  rw [mul_comm x.imI (-((b⁻¹ : Rˣ) : R) * nu),
    mul_comm x.imI (((b⁻¹ : Rˣ) : R) * mu),
    mul_comm x.imJ mu, mul_comm x.imK nu, add_smul]
  abel

/-- Matrix form of a local superderivation of degree $1$ on $\mathcal{H}^{a,b}$: evaluating on
the basis $\{1, i, j, k\}$ and on $i + j$ and $i + k$ forces $\mu^i = \mu^j$ and
$\nu^i = \nu^k$. -/
theorem thm_3_2_matrix_of_isLocalSuperderivation_one
    {Δ : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hΔ : IsLocalSuperderivation (quatGrading R a b) 1 Δ) :
    ∃ mu nu : R, toQuatMatrix R a b Δ = oddSuperderivationMatrix R a b mu nu := by
  rcases local_one_eval_formula hΔ 1 with ⟨_, _, h0⟩
  rcases local_one_eval_formula hΔ (qi R a b) with ⟨muI, nuI, h1⟩
  rcases local_one_eval_formula hΔ (qj R a b) with ⟨muJ, _, h2⟩
  rcases local_one_eval_formula hΔ (qk R a b) with ⟨_, nuK, h3⟩
  rcases local_one_eval_formula hΔ (qi R a b + qj R a b) with ⟨muIJ, nuIJ, h12⟩
  rcases local_one_eval_formula hΔ (qi R a b + qk R a b) with ⟨muIK, nuIK, h13⟩
  have h0' : Δ 1 = 0 := by simpa using h0
  have h1' : Δ (qi R a b) =
      (-((b⁻¹ : Rˣ) : R) * nuI) • qj R a b + (((b⁻¹ : Rˣ) : R) * muI) • qk R a b := by
    simpa using h1
  have h2' : Δ (qj R a b) = muJ • (1 : GenQuat R a b) := by simpa using h2
  have h3' : Δ (qk R a b) = nuK • (1 : GenQuat R a b) := by simpa using h3
  have h12' : Δ (qi R a b + qj R a b) =
      muIJ • (1 : GenQuat R a b) + (-((b⁻¹ : Rˣ) : R) * nuIJ) • qj R a b +
        (((b⁻¹ : Rˣ) : R) * muIJ) • qk R a b := by simpa using h12
  have h13' : Δ (qi R a b + qk R a b) =
      nuIK • (1 : GenQuat R a b) + (-((b⁻¹ : Rˣ) : R) * nuIK) • qj R a b +
        (((b⁻¹ : Rˣ) : R) * muIK) • qk R a b := by simpa using h13
  have hlin12 : Δ (qi R a b + qj R a b) =
      muJ • (1 : GenQuat R a b) + (-((b⁻¹ : Rˣ) : R) * nuI) • qj R a b +
        (((b⁻¹ : Rˣ) : R) * muI) • qk R a b := by
    rw [map_add, h1', h2']
    abel
  have hlin13 : Δ (qi R a b + qk R a b) =
      nuK • (1 : GenQuat R a b) + (-((b⁻¹ : Rˣ) : R) * nuI) • qj R a b +
        (((b⁻¹ : Rˣ) : R) * muI) • qk R a b := by
    rw [map_add, h1', h3']
    abel
  have hmuIJ_J : muIJ = muJ := by
    have hre := congrArg QuaternionAlgebra.re (h12'.symm.trans hlin12)
    simpa using hre
  have hmuIJ_I : muIJ = muI := by
    have hk := congrArg QuaternionAlgebra.imK (h12'.symm.trans hlin12)
    have hbk : ((b⁻¹ : Rˣ) : R) * muIJ = ((b⁻¹ : Rˣ) : R) * muI := by simpa using hk
    calc
      muIJ = ((b : R) * ((b⁻¹ : Rˣ) : R)) * muIJ := by simp
      _ = (b : R) * (((b⁻¹ : Rˣ) : R) * muIJ) := by ring
      _ = (b : R) * (((b⁻¹ : Rˣ) : R) * muI) := by rw [hbk]
      _ = ((b : R) * ((b⁻¹ : Rˣ) : R)) * muI := by ring
      _ = muI := by simp
  have hnuIK_K : nuIK = nuK := by
    have hre := congrArg QuaternionAlgebra.re (h13'.symm.trans hlin13)
    simpa using hre
  have hnuIK_I : nuIK = nuI := by
    have hj := congrArg QuaternionAlgebra.imJ (h13'.symm.trans hlin13)
    have hbj : -((b⁻¹ : Rˣ) : R) * nuIK = -((b⁻¹ : Rˣ) : R) * nuI := by simpa using hj
    calc
      nuIK = ((b : R) * ((b⁻¹ : Rˣ) : R)) * nuIK := by simp
      _ = -(b : R) * (-((b⁻¹ : Rˣ) : R) * nuIK) := by ring
      _ = -(b : R) * (-((b⁻¹ : Rˣ) : R) * nuI) := by rw [hbj]
      _ = ((b : R) * ((b⁻¹ : Rˣ) : R)) * nuI := by ring
      _ = nuI := by simp
  have hmu_eq : muI = muJ := hmuIJ_I.symm.trans hmuIJ_J
  have hnu_eq : nuI = nuK := hnuIK_I.symm.trans hnuIK_K
  refine ⟨muJ, nuK, ?_⟩
  ext p q
  rw [toQuatMatrix_apply, oddSuperderivationMatrix_apply]
  fin_cases q <;> dsimp only
  · rw [show quatBasis R a b ⟨0, _⟩ = 1 from quatBasis_zero, h0']; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨1, _⟩ = qi R a b from quatBasis_one, h1', hmu_eq, hnu_eq]
    fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨2, _⟩ = qj R a b from quatBasis_two, h2']; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨3, _⟩ = qk R a b from quatBasis_three, h3']; fin_cases p <;> simp

/-- **Theorem 3.2**: Every local superderivation of degree $1$ on
$\mathcal{H}^{a,b}$ is a superderivation of degree $1$. -/
theorem thm_3_2_isSuperderivation_one_of_isLocalSuperderivation
    {Δ : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hΔ : IsLocalSuperderivation (quatGrading R a b) 1 Δ) :
    IsSuperderivation (quatGrading R a b) 1 Δ := by
  rcases thm_3_2_matrix_of_isLocalSuperderivation_one hΔ with ⟨mu, nu, hM⟩
  have hreal := isSuperderivation_one_inner_realization (a := a) (b := b) mu nu
  let x₁ : GenQuat R a b :=
    (-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
      (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b
  have heq : Δ = innerSuperderivation (quatGrading R a b) 1 x₁ :=
    (toQuatMatrix R a b).injective (hM.trans hreal.2.symm)
  rw [heq]
  exact hreal.1

/-- Equivalence of local superderivations and superderivations of degree $1$ on
$\mathcal{H}^{a,b}$. -/
theorem isLocalSuperderivation_one_iff_isSuperderivation
    {Δ : GenQuat R a b →ₗ[R] GenQuat R a b} :
    IsLocalSuperderivation (quatGrading R a b) 1 Δ ↔
      IsSuperderivation (quatGrading R a b) 1 Δ :=
  ⟨thm_3_2_isSuperderivation_one_of_isLocalSuperderivation,
    IsSuperderivation.isLocalSuperderivation⟩

end DegreeOneLocal

/-! ### Non-degenerate concrete witnesses on $\mathcal{H}^{2,3}(\mathbb{Q})$ -/

section Witnesses

/-- Non-trivial degree-$0$ local superderivation witness on $\mathcal{H}^{2,3}(\mathbb{Q})$. -/
theorem exists_nonzero_localSuperderivation_zero_witness :
    let a : ℚˣ := Units.mk0 2 (by norm_num)
    let b : ℚˣ := Units.mk0 3 (by norm_num)
    ∃ Δ : GenQuat ℚ a b →ₗ[ℚ] GenQuat ℚ a b,
      IsLocalSuperderivation (quatGrading ℚ a b) 0 Δ ∧
      IsSuperderivation (quatGrading ℚ a b) 0 Δ ∧
      Δ ≠ 0 := by
  intro a b
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let Δ := innerSuperderivation (quatGrading ℚ a b) 0
    ((⅟(2 : ℚ) * (1 : ℚ)) • qi ℚ a b)
  have hreal := isSuperderivation_zero_inner_realization (a := a) (b := b) (1 : ℚ)
  refine ⟨Δ, IsSuperderivation.isLocalSuperderivation hreal.1, hreal.1, ?_⟩
  intro hzero
  have hmat := congrArg (toQuatMatrix ℚ a b) hzero
  rw [map_zero, hreal.2] at hmat
  have hentry := congrFun (congrFun hmat 3) 2
  simp at hentry

/-- Non-trivial degree-$1$ local superderivation witness on $\mathcal{H}^{2,3}(\mathbb{Q})$. -/
theorem exists_nonzero_localSuperderivation_one_witness :
    let a : ℚˣ := Units.mk0 2 (by norm_num)
    let b : ℚˣ := Units.mk0 3 (by norm_num)
    ∃ Δ : GenQuat ℚ a b →ₗ[ℚ] GenQuat ℚ a b,
      IsLocalSuperderivation (quatGrading ℚ a b) 1 Δ ∧
      IsSuperderivation (quatGrading ℚ a b) 1 Δ ∧
      Δ ≠ 0 := by
  intro a b
  have : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let x₁ : GenQuat ℚ a b :=
    (-(⅟(2 : ℚ) * ((b⁻¹ : ℚˣ) : ℚ) * (1 : ℚ))) • qj ℚ a b +
      (-(⅟(2 : ℚ) * ((a⁻¹ : ℚˣ) : ℚ) * ((b⁻¹ : ℚˣ) : ℚ) * (0 : ℚ))) •
        qk ℚ a b
  let Δ := innerSuperderivation (quatGrading ℚ a b) 1 x₁
  have hreal := isSuperderivation_one_inner_realization (a := a) (b := b) (1 : ℚ) (0 : ℚ)
  refine ⟨Δ, IsSuperderivation.isLocalSuperderivation hreal.1, hreal.1, ?_⟩
  intro hzero
  have hmat := congrArg (toQuatMatrix ℚ a b) hzero
  rw [map_zero, hreal.2] at hmat
  have hentry := congrFun (congrFun hmat 0) 2
  simp at hentry

end Witnesses

end Papers.arxiv_2511_12555
