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

public import Papers.arxiv_2511_12555.QuaternionSuperalgebra

/-!
# Classification of Superderivations of Generalized Quaternion Algebras

This module formalizes Section 3 (Propositions 3.1, 3.2, the general matrix form in Theorem 3.4,
and Corollary 3.5) of `arXiv:2511.12555`:

1. Explicit $4 \times 4$ matrix characterizations of even (`degree 0`) and odd (`degree 1`)
   superderivations on $\mathcal{H}^{a,b}$ over any commutative ring $R$ with
   $2, a, b \in R^\times$.
2. General $3$-parameter matrix representation of $\mathrm{Der}_s(\mathcal{H}^{a,b})$.
3. Proof that every superderivation on $\mathcal{H}^{a,b}$ is inner, so
   $\mathrm{Der}_s(\mathcal{H}^{a,b}) = \mathrm{Inn}_s(\mathcal{H}^{a,b})$ and
   $\mathrm{Out}_s(\mathcal{H}^{a,b}) = 0$.

## Main declarations

- `evenSuperderivationMatrix`, `oddSuperderivationMatrix`, `totalSuperderivationMatrix`:
  the canonical $4 \times 4$ matrix forms of even, odd, and total superderivations.
- `prop_3_1_matrix_of_isSuperderivation_zero`, `isSuperderivation_zero_basis`:
  Proposition 3.1 characterizing superderivations of degree $0$.
- `prop_3_2_matrix_of_isSuperderivation_one`, `isSuperderivation_one_basis`:
  Proposition 3.2 characterizing superderivations of degree $1$.
- `thm_3_4_matrix_of_mem_totalSuperderivationSubmodule`: general matrix representation of
  $D \in \mathrm{Der}_s(\mathcal{H}^{a,b})$.
- `cor_3_5_superderivation_eq_inner`, `cor_3_5_subsingleton_outerSuperderivation`:
  Corollary 3.5 showing $\mathrm{Der}_s(\mathcal{H}^{a,b}) = \mathrm{Inn}_s(\mathcal{H}^{a,b})$
  and $\mathrm{Out}_s(\mathcal{H}^{a,b}) = 0$.

## Source correspondence

- `main.tex`: Proposition 3.1 (`\label{pr1}`, lines 281–285),
  Proposition 3.2 (`\label{pr2}`, lines 286–290), general matrix representation (lines 674–688),
  and Corollary 3.5 (lines 692–695).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12555

open Superalgebra Matrix

/-! ### Canonical $4 \times 4$ superderivation matrices -/

section MatrixTemplates

/-- Matrix template of a degree-$0$ superderivation of $\mathcal{H}^{a,b}$ parameterized by
$\lambda \in R$. -/
def evenSuperderivationMatrix (R : Type*) [CommRing R] (a _b : Rˣ) (lam : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun p q : Fin 4 ↦
    match p, q with
    | 2, 3 => -(a : R) * lam
    | 3, 2 => lam
    | _, _ => 0

/-- Matrix template of a degree-$1$ superderivation of $\mathcal{H}^{a,b}$ parameterized by
$\mu, \nu \in R$. -/
def oddSuperderivationMatrix (R : Type*) [CommRing R] (_a b : Rˣ) (mu nu : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun p q : Fin 4 ↦
    match p, q with
    | 0, 2 => mu
    | 0, 3 => nu
    | 2, 1 => -((b⁻¹ : Rˣ) : R) * nu
    | 3, 1 => ((b⁻¹ : Rˣ) : R) * mu
    | _, _ => 0

/-- General matrix template of a total superderivation
$D = D_0 + D_1 \in \mathrm{Der}_s(\mathcal{H}^{a,b})$ parameterized by
$(\lambda, \mu, \nu) \in R^3$. -/
def totalSuperderivationMatrix (R : Type*) [CommRing R] (a b : Rˣ) (lam mu nu : R) :
    Matrix (Fin 4) (Fin 4) R :=
  evenSuperderivationMatrix R a b lam + oddSuperderivationMatrix R a b mu nu

variable (R : Type*) [CommRing R] (a b : Rˣ)

@[simp, grind =] theorem evenSuperderivationMatrix_apply (lam : R) (p q : Fin 4) :
    evenSuperderivationMatrix R a b lam p q =
      match p, q with
      | 2, 3 => -(a : R) * lam
      | 3, 2 => lam
      | _, _ => 0 := by rfl

@[simp, grind =] theorem oddSuperderivationMatrix_apply (mu nu : R) (p q : Fin 4) :
    oddSuperderivationMatrix R a b mu nu p q =
      match p, q with
      | 0, 2 => mu
      | 0, 3 => nu
      | 2, 1 => -((b⁻¹ : Rˣ) : R) * nu
      | 3, 1 => ((b⁻¹ : Rˣ) : R) * mu
      | _, _ => 0 := by rfl

@[simp, grind =] theorem totalSuperderivationMatrix_apply (lam mu nu : R) (p q : Fin 4) :
    totalSuperderivationMatrix R a b lam mu nu p q =
      evenSuperderivationMatrix R a b lam p q + oddSuperderivationMatrix R a b mu nu p q := by rfl

end MatrixTemplates

/-! ### Private algebraic cancellation helpers -/

section Helpers

private lemma cancel_two_unit {R : Type*} [CommRing R] [Invertible (2 : R)] {u : Rˣ} {x : R}
    (h : (2 : R) * (u : R) * x = 0) : x = 0 := by
  have h1 : (⅟(2 : R) * ((u⁻¹ : Rˣ) : R)) * ((2 : R) * (u : R) * x) = 0 := by
    rw [h, mul_zero]
  have h2 : (⅟(2 : R) * ((u⁻¹ : Rˣ) : R)) * ((2 : R) * (u : R) * x) = x := by
    calc
      (⅟(2 : R) * ((u⁻¹ : Rˣ) : R)) * ((2 : R) * (u : R) * x)
          = (⅟(2 : R) * (2 : R)) * (((u⁻¹ : Rˣ) : R) * (u : R)) * x := by ring
      _ = 1 * 1 * x := by simp
      _ = x := by ring
  rwa [h2] at h1

private lemma cancel_two {R : Type*} [CommRing R] [Invertible (2 : R)] {x : R}
    (h : (2 : R) * x = 0) : x = 0 := by
  have h1 : ⅟(2 : R) * ((2 : R) * x) = 0 := by rw [h, mul_zero]
  rwa [← mul_assoc, invOf_mul_self, one_mul] at h1

end Helpers

/-! ### Proposition 3.1: Superderivations of degree $0$ -/

section DegreeZero

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

/-- Basis characterization of a superderivation of degree $0$ on $\mathcal{H}^{a,b}$. -/
theorem isSuperderivation_zero_basis {d : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hd : IsSuperderivation (quatGrading R a b) 0 d) :
    ∃ lam : R,
      d 1 = 0 ∧
      d (qi R a b) = 0 ∧
      d (qj R a b) = lam • qk R a b ∧
      d (qk R a b) = (-(a : R) * lam) • qj R a b := by
  have h1 : d 1 = 0 := hd.map_one
  have hi_mem : qi R a b ∈ quatGrading R a b 0 := by
    rw [mem_quatGrading_zero_iff]; exact ⟨by simp, by simp⟩
  have hj_mem : qj R a b ∈ quatGrading R a b 1 := by
    rw [mem_quatGrading_one_iff]; exact ⟨by simp, by simp⟩
  have hdi_mem : d (qi R a b) ∈ quatGrading R a b 0 := by
    simpa only [add_zero] using hd.map_mem hi_mem
  have hdj_mem : d (qj R a b) ∈ quatGrading R a b 1 := by
    simpa only [add_zero] using hd.map_mem hj_mem
  rcases (mem_quatGrading_zero_iff R a b).mp hdi_mem with ⟨hdi_j, hdi_k⟩
  rcases (mem_quatGrading_one_iff R a b).mp hdj_mem with ⟨hdj_re, hdj_i⟩
  have hdi_sq : d (qi R a b * qi R a b) = 0 := by
    rw [qi_mul_qi, map_smul, h1, smul_zero]
  rw [hd.leibniz hi_mem (qi R a b), koszulSign_zero_left, one_smul] at hdi_sq
  have hdi_imI_eq : (2 : R) * (a : R) * (d (qi R a b)).imI = 0 := by
    have hre : -((a : R) * (d (qi R a b)).imI) + -((a : R) * (d (qi R a b)).imI) = 0 := by
      simpa [hdi_j, hdi_k] using congrArg QuaternionAlgebra.re hdi_sq
    calc
      (2 : R) * (a : R) * (d (qi R a b)).imI
          = -(-((a : R) * (d (qi R a b)).imI) + -((a : R) * (d (qi R a b)).imI)) := by ring
      _ = -0 := by rw [hre]
      _ = 0 := neg_zero
  have hdi_re_eq : (2 : R) * (d (qi R a b)).re = 0 := by
    have him : (d (qi R a b)).re + (d (qi R a b)).re = 0 := by
      simpa [hdi_j, hdi_k] using congrArg QuaternionAlgebra.imI hdi_sq
    rwa [← two_mul] at him
  have hdi_zero : d (qi R a b) = 0 := by
    ext
    · exact cancel_two hdi_re_eq
    · exact cancel_two_unit (u := a) hdi_imI_eq
    · exact hdi_j
    · exact hdi_k
  have hdj_sq : d (qj R a b * qj R a b) = 0 := by
    rw [qj_mul_qj, map_smul, h1, smul_zero]
  rw [hd.leibniz hj_mem (qj R a b), koszulSign_zero_left, one_smul] at hdj_sq
  have hdj_imJ_eq : (2 : R) * (b : R) * (d (qj R a b)).imJ = 0 := by
    have hre : -((b : R) * (d (qj R a b)).imJ) + -((b : R) * (d (qj R a b)).imJ) = 0 := by
      simpa [hdj_re, hdj_i] using congrArg QuaternionAlgebra.re hdj_sq
    calc
      (2 : R) * (b : R) * (d (qj R a b)).imJ
          = -(-((b : R) * (d (qj R a b)).imJ) + -((b : R) * (d (qj R a b)).imJ)) := by ring
      _ = -0 := by rw [hre]
      _ = 0 := neg_zero
  have hdj_imJ : (d (qj R a b)).imJ = 0 := cancel_two_unit (u := b) hdj_imJ_eq
  refine ⟨(d (qj R a b)).imK, h1, hdi_zero, ?_, ?_⟩
  · ext <;> simp [hdj_re, hdj_i, hdj_imJ]
  · have hdk : d (qk R a b) = d (qi R a b * qj R a b) := by rw [qi_mul_qj]
    rw [hdk, hd.leibniz hi_mem (qj R a b), hdi_zero, zero_mul, zero_add,
      koszulSign_zero_left, one_smul]
    ext <;> simp [hdj_re, hdj_i, hdj_imJ]

/-- **Proposition 3.1**: Every superderivation $d$ of degree $0$ on
$\mathcal{H}^{a,b}$ has matrix representation `evenSuperderivationMatrix R a b lam` for some
$\lambda \in R$. -/
theorem prop_3_1_matrix_of_isSuperderivation_zero {d : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hd : IsSuperderivation (quatGrading R a b) 0 d) :
    ∃ lam : R, toQuatMatrix R a b d = evenSuperderivationMatrix R a b lam := by
  rcases isSuperderivation_zero_basis hd with ⟨lam, h1, hi, hj, hk⟩
  refine ⟨lam, ?_⟩
  ext p q
  rw [toQuatMatrix_apply, evenSuperderivationMatrix_apply]
  fin_cases p <;> fin_cases q <;> simp [h1, hi, hj, hk]

/-- Explicit inner realization of any degree-$0$ superderivation matrix via
$x_0 = \frac{\lambda}{2} i \in \mathcal{A}_0$. -/
theorem isSuperderivation_zero_inner_realization (lam : R) :
    let d := innerSuperderivation (quatGrading R a b) 0 ((⅟(2 : R) * lam) • qi R a b)
    IsSuperderivation (quatGrading R a b) 0 d ∧
      toQuatMatrix R a b d = evenSuperderivationMatrix R a b lam := by
  dsimp only
  have hmem : (⅟(2 : R) * lam) • qi R a b ∈ quatGrading R a b 0 := by
    rw [mem_quatGrading_zero_iff]; simp
  refine ⟨isSuperderivation_innerSuperderivation hmem, ?_⟩
  have htwo : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  have h0 : innerSuperderivation (quatGrading R a b) 0 ((⅟(2 : R) * lam) • qi R a b) 1 = 0 := by
    simp [innerSuperderivation_apply]
  have h1 : innerSuperderivation (quatGrading R a b) 0 ((⅟(2 : R) * lam) • qi R a b)
      (qi R a b) = 0 := by
    ext <;> simp [innerSuperderivation_apply]
  have h2_imK : ⅟(2 : R) * lam + ⅟(2 : R) * lam = lam := by
    calc
      ⅟(2 : R) * lam + ⅟(2 : R) * lam = ((2 : R) * ⅟(2 : R)) * lam := by ring
      _ = lam := by rw [htwo, one_mul]
  have h2 : innerSuperderivation (quatGrading R a b) 0 ((⅟(2 : R) * lam) • qi R a b)
      (qj R a b) = lam • qk R a b := by
    ext <;> simp [innerSuperderivation_apply, h2_imK]
  have h3_imJ : -(⅟(2 : R) * lam * (a : R)) - ⅟(2 : R) * lam * (a : R) = -((a : R) * lam) := by
    calc
      -(⅟(2 : R) * lam * (a : R)) - ⅟(2 : R) * lam * (a : R)
          = -((2 : R) * ⅟(2 : R)) * (a : R) * lam := by ring
      _ = -((a : R) * lam) := by rw [htwo]; ring
  have h3 : innerSuperderivation (quatGrading R a b) 0 ((⅟(2 : R) * lam) • qi R a b)
      (qk R a b) = (-(a : R) * lam) • qj R a b := by
    ext <;> simp [innerSuperderivation_apply, h3_imJ]
  ext p q
  rw [toQuatMatrix_apply, evenSuperderivationMatrix_apply]
  fin_cases q <;> dsimp only
  · rw [show quatBasis R a b ⟨0, _⟩ = 1 from quatBasis_zero, h0]; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨1, _⟩ = qi R a b from quatBasis_one, h1]; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨2, _⟩ = qj R a b from quatBasis_two, h2]; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨3, _⟩ = qk R a b from quatBasis_three, h3]; fin_cases p <;> simp

end DegreeZero

/-! ### Proposition 3.2: Superderivations of degree $1$ -/

section DegreeOne

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

/-- Basis characterization of a superderivation of degree $1$ on $\mathcal{H}^{a,b}$. -/
theorem isSuperderivation_one_basis {d : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hd : IsSuperderivation (quatGrading R a b) 1 d) :
    ∃ mu nu : R,
      d 1 = 0 ∧
      d (qi R a b) =
        (-((b⁻¹ : Rˣ) : R) * nu) • qj R a b + (((b⁻¹ : Rˣ) : R) * mu) • qk R a b ∧
      d (qj R a b) = mu • (1 : GenQuat R a b) ∧
      d (qk R a b) = nu • (1 : GenQuat R a b) := by
  have h1 : d 1 = 0 := hd.map_one
  have hi_mem : qi R a b ∈ quatGrading R a b 0 := by
    rw [mem_quatGrading_zero_iff]; exact ⟨by simp, by simp⟩
  have hj_mem : qj R a b ∈ quatGrading R a b 1 := by
    rw [mem_quatGrading_one_iff]; exact ⟨by simp, by simp⟩
  have hk_mem : qk R a b ∈ quatGrading R a b 1 := by
    rw [mem_quatGrading_one_iff]; exact ⟨by simp, by simp⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hdi_mem : d (qi R a b) ∈ quatGrading R a b 1 := by
    simpa only [zero_add] using hd.map_mem hi_mem
  have hdj_mem : d (qj R a b) ∈ quatGrading R a b 0 := by
    simpa only [h11] using hd.map_mem hj_mem
  have hdk_mem : d (qk R a b) ∈ quatGrading R a b 0 := by
    simpa only [h11] using hd.map_mem hk_mem
  rcases (mem_quatGrading_one_iff R a b).mp hdi_mem with ⟨hdi_re, hdi_i⟩
  rcases (mem_quatGrading_zero_iff R a b).mp hdj_mem with ⟨hdj_j, hdj_k⟩
  rcases (mem_quatGrading_zero_iff R a b).mp hdk_mem with ⟨hdk_j, hdk_k⟩
  have hdj_sq : d (qj R a b * qj R a b) = 0 := by
    rw [qj_mul_qj, map_smul, h1, smul_zero]
  rw [hd.leibniz hj_mem (qj R a b), koszulSign_one_one, Units.neg_smul, one_smul] at hdj_sq
  have hdj_imI_eq : (2 : R) * (d (qj R a b)).imI = 0 := by
    have hk_comp : (d (qj R a b)).imI + (d (qj R a b)).imI = 0 := by
      simpa [hdj_j, hdj_k] using congrArg QuaternionAlgebra.imK hdj_sq
    rwa [← two_mul] at hk_comp
  have hdj_imI : (d (qj R a b)).imI = 0 := cancel_two hdj_imI_eq
  have hdk_sq : d (qk R a b * qk R a b) = 0 := by
    rw [qk_mul_qk, map_smul, h1, smul_zero]
  rw [hd.leibniz hk_mem (qk R a b), koszulSign_one_one, Units.neg_smul, one_smul] at hdk_sq
  have hdk_imI_eq : (2 : R) * (a : R) * (d (qk R a b)).imI = 0 := by
    have hj_comp : -((a : R) * (d (qk R a b)).imI) + -((a : R) * (d (qk R a b)).imI) = 0 := by
      simpa [hdk_j, hdk_k] using congrArg QuaternionAlgebra.imJ hdk_sq
    calc
      (2 : R) * (a : R) * (d (qk R a b)).imI
          = -(-((a : R) * (d (qk R a b)).imI) + -((a : R) * (d (qk R a b)).imI)) := by ring
      _ = -0 := by rw [hj_comp]
      _ = 0 := neg_zero
  have hdk_imI : (d (qk R a b)).imI = 0 := cancel_two_unit (u := a) hdk_imI_eq
  have hdj_eq : d (qj R a b) = (d (qj R a b)).re • (1 : GenQuat R a b) := by
    ext <;> simp [hdj_imI, hdj_j, hdj_k]
  have hdk_eq : d (qk R a b) = (d (qk R a b)).re • (1 : GenQuat R a b) := by
    ext <;> simp [hdk_imI, hdk_j, hdk_k]
  have hij : d (qk R a b) = d (qi R a b * qj R a b) := by rw [qi_mul_qj]
  rw [hd.leibniz hi_mem (qj R a b), koszulSign_zero_right, one_smul, hdk_eq, hdj_eq] at hij
  have hre_rel : (d (qk R a b)).re = -(b : R) * (d (qi R a b)).imJ := by
    simpa [hdi_re, hdi_i] using congrArg QuaternionAlgebra.re hij
  have himI_rel : (0 : R) = -(b : R) * (d (qi R a b)).imK + (d (qj R a b)).re := by
    simpa [hdi_re, hdi_i] using congrArg QuaternionAlgebra.imI hij
  have hdi_imJ : (d (qi R a b)).imJ = -((b⁻¹ : Rˣ) : R) * (d (qk R a b)).re := by
    calc
      (d (qi R a b)).imJ = (((b⁻¹ : Rˣ) : R) * (b : R)) * (d (qi R a b)).imJ := by simp
      _ = -((b⁻¹ : Rˣ) : R) * (-(b : R) * (d (qi R a b)).imJ) := by ring
      _ = -((b⁻¹ : Rˣ) : R) * (d (qk R a b)).re := by rw [← hre_rel]
  have hdi_imK : (d (qi R a b)).imK = ((b⁻¹ : Rˣ) : R) * (d (qj R a b)).re := by
    have hb_imK : (b : R) * (d (qi R a b)).imK = (d (qj R a b)).re := by
      calc
        (b : R) * (d (qi R a b)).imK
            = (-(b : R) * (d (qi R a b)).imK + (d (qj R a b)).re) +
                (b : R) * (d (qi R a b)).imK := by rw [← himI_rel, zero_add]
        _ = (d (qj R a b)).re := by ring
    calc
      (d (qi R a b)).imK = (((b⁻¹ : Rˣ) : R) * (b : R)) * (d (qi R a b)).imK := by simp
      _ = ((b⁻¹ : Rˣ) : R) * ((b : R) * (d (qi R a b)).imK) := by ring
      _ = ((b⁻¹ : Rˣ) : R) * (d (qj R a b)).re := by rw [hb_imK]
  refine ⟨(d (qj R a b)).re, (d (qk R a b)).re, h1, ?_, hdj_eq, hdk_eq⟩
  ext <;> simp [hdi_re, hdi_i, hdi_imJ, hdi_imK]

/-- **Proposition 3.2**: Every superderivation $d$ of degree $1$ on
$\mathcal{H}^{a,b}$ has matrix representation `oddSuperderivationMatrix R a b mu nu` for some
$\mu, \nu \in R$. -/
theorem prop_3_2_matrix_of_isSuperderivation_one {d : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hd : IsSuperderivation (quatGrading R a b) 1 d) :
    ∃ mu nu : R, toQuatMatrix R a b d = oddSuperderivationMatrix R a b mu nu := by
  rcases isSuperderivation_one_basis hd with ⟨mu, nu, h1, hi, hj, hk⟩
  refine ⟨mu, nu, ?_⟩
  ext p q
  rw [toQuatMatrix_apply, oddSuperderivationMatrix_apply]
  fin_cases p <;> fin_cases q <;> simp [h1, hi, hj, hk]

/-- Explicit inner realization of any degree-$1$ superderivation matrix via
$x_1 = -(2b)^{-1}\mu j - (2ab)^{-1}\nu k \in \mathcal{A}_1$. -/
theorem isSuperderivation_one_inner_realization (mu nu : R) :
    let x₁ : GenQuat R a b :=
      (-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
        (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b
    let d := innerSuperderivation (quatGrading R a b) 1 x₁
    IsSuperderivation (quatGrading R a b) 1 d ∧
      toQuatMatrix R a b d = oddSuperderivationMatrix R a b mu nu := by
  dsimp only
  have hmem :
      (-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
        (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b ∈
      quatGrading R a b 1 := by
    rw [mem_quatGrading_one_iff]; simp
  refine ⟨isSuperderivation_innerSuperderivation hmem, ?_⟩
  have htwo : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  have hb : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv b
  have h0 : innerSuperderivation (quatGrading R a b) 1
      ((-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
        (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b) 1 = 0 := by
    ext <;> simp [innerSuperderivation_apply]
  have h1_imJ :
      -((a : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) -
          (a : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu) =
        -(((b⁻¹ : Rˣ) : R) * nu) := by
    calc
      -((a : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) -
          (a : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)
          = -((2 : R) * ⅟(2 : R)) * ((a : R) * ((a⁻¹ : Rˣ) : R)) *
              ((b⁻¹ : Rˣ) : R) * nu := by ring
      _ = -(((b⁻¹ : Rˣ) : R) * nu) := by rw [htwo, ha]; ring
  have h1_imK :
      ⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu + ⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu =
        ((b⁻¹ : Rˣ) : R) * mu := by
    calc
      ⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu + ⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu
          = ((2 : R) * ⅟(2 : R)) * ((b⁻¹ : Rˣ) : R) * mu := by ring
      _ = ((b⁻¹ : Rˣ) : R) * mu := by rw [htwo, one_mul]
  have h1 : innerSuperderivation (quatGrading R a b) 1
      ((-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
        (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b) (qi R a b) =
      (-((b⁻¹ : Rˣ) : R) * nu) • qj R a b + (((b⁻¹ : Rˣ) : R) * mu) • qk R a b := by
    ext <;> simp [innerSuperderivation_apply, h1_imJ, h1_imK]
  have h2_re :
      (b : R) * (⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu) +
          (b : R) * (⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu) = mu := by
    calc
      (b : R) * (⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu) +
          (b : R) * (⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)
          = ((2 : R) * ⅟(2 : R)) * ((b : R) * ((b⁻¹ : Rˣ) : R)) * mu := by ring
      _ = mu := by rw [htwo, hb, one_mul, one_mul]
  have h2 : innerSuperderivation (quatGrading R a b) 1
      ((-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
        (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b) (qj R a b) =
      mu • (1 : GenQuat R a b) := by
    ext <;> simp [innerSuperderivation_apply, h2_re]
  have h3_re :
      (a : R) * (b : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu) +
          (a : R) * (b : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu) = nu := by
    calc
      (a : R) * (b : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu) +
          (a : R) * (b : R) * (⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)
          = ((2 : R) * ⅟(2 : R)) * ((a : R) * ((a⁻¹ : Rˣ) : R)) *
              ((b : R) * ((b⁻¹ : Rˣ) : R)) * nu := by ring
      _ = nu := by rw [htwo, ha, hb]; ring
  have h3 : innerSuperderivation (quatGrading R a b) 1
      ((-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
        (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b) (qk R a b) =
      nu • (1 : GenQuat R a b) := by
    ext <;> simp [innerSuperderivation_apply, h3_re]
  ext p q
  rw [toQuatMatrix_apply, oddSuperderivationMatrix_apply]
  fin_cases q <;> dsimp only
  · rw [show quatBasis R a b ⟨0, _⟩ = 1 from quatBasis_zero, h0]; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨1, _⟩ = qi R a b from quatBasis_one, h1]; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨2, _⟩ = qj R a b from quatBasis_two, h2]; fin_cases p <;> simp
  · rw [show quatBasis R a b ⟨3, _⟩ = qk R a b from quatBasis_three, h3]; fin_cases p <;> simp

end DegreeOne

/-! ### General matrix representation and Corollary 3.5 (`Der_s = Inn_s`, `Out_s = 0`) -/

section TotalAndOuter

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

/-- **Theorem 3.4 (matrix representation)**: Every superderivation
$D \in \mathrm{Der}_s(\mathcal{H}^{a,b})$ has matrix representation
`totalSuperderivationMatrix R a b lam mu nu` for some $\lambda, \mu, \nu \in R$. -/
theorem thm_3_4_matrix_of_mem_totalSuperderivationSubmodule
    {D : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hD : D ∈ totalSuperderivationSubmodule (quatGrading R a b)) :
    ∃ lam mu nu : R, toQuatMatrix R a b D = totalSuperderivationMatrix R a b lam mu nu := by
  rcases (mem_totalSuperderivationSubmodule_iff (quatGrading R a b)).mp hD with
    ⟨D₀, D₁, h₀, h₁, rfl⟩
  rcases prop_3_1_matrix_of_isSuperderivation_zero h₀ with ⟨lam, hM₀⟩
  rcases prop_3_2_matrix_of_isSuperderivation_one h₁ with ⟨mu, nu, hM₁⟩
  refine ⟨lam, mu, nu, ?_⟩
  rw [map_add, hM₀, hM₁]
  rfl

/-- **Corollary 3.5 (Part 1)**: Every superderivation $D \in \mathrm{Der}_s(\mathcal{H}^{a,b})$ is
an inner superderivation $I_x$ for an explicit element $x \in \mathcal{H}^{a,b}$. -/
theorem cor_3_5_superderivation_eq_inner {D : GenQuat R a b →ₗ[R] GenQuat R a b}
    (hD : D ∈ totalSuperderivationSubmodule (quatGrading R a b)) :
    ∃ x : GenQuat R a b, totalInnerSuperderivation (quatGrading R a b) x = D := by
  rcases thm_3_4_matrix_of_mem_totalSuperderivationSubmodule hD with ⟨lam, mu, nu, hM⟩
  let x₀ : GenQuat R a b := (⅟(2 : R) * lam) • qi R a b
  let x₁ : GenQuat R a b :=
    (-(⅟(2 : R) * ((b⁻¹ : Rˣ) : R) * mu)) • qj R a b +
      (-(⅟(2 : R) * ((a⁻¹ : Rˣ) : R) * ((b⁻¹ : Rˣ) : R) * nu)) • qk R a b
  refine ⟨x₀ + x₁, ?_⟩
  apply (toQuatMatrix R a b).injective
  have hx0_even : x₀ ∈ quatGrading R a b 0 := by
    rw [mem_quatGrading_zero_iff]; simp [x₀]
  have hx1_odd : x₁ ∈ quatGrading R a b 1 := by
    rw [mem_quatGrading_one_iff]; simp [x₁]
  have hp0 : proj (quatGrading R a b) 0 (x₀ + x₁) = x₀ := by
    rw [map_add, proj_of_mem_same _ hx0_even, proj_of_mem_ne _ hx1_odd (by decide), add_zero]
  have hp1 : proj (quatGrading R a b) 1 (x₀ + x₁) = x₁ := by
    rw [map_add, proj_of_mem_ne _ hx0_even (by decide), proj_of_mem_same _ hx1_odd, zero_add]
  rw [totalInnerSuperderivation_def, hp0, hp1, map_add,
    (isSuperderivation_zero_inner_realization (a := a) (b := b) lam).2,
    (isSuperderivation_one_inner_realization (a := a) (b := b) mu nu).2, hM]
  rfl

/-- **Corollary 3.5 (Part 2)**:
$\mathrm{Inn}_s(\mathcal{H}^{a,b}) = \mathrm{Der}_s(\mathcal{H}^{a,b})$. -/
theorem cor_3_5_totalInnerSuperderivationSubmodule_eq_top :
    totalInnerSuperderivationSubmodule (quatGrading R a b) = ⊤ := by
  rw [eq_top_iff]
  intro D _
  rw [mem_totalInnerSuperderivationSubmodule_iff]
  exact cor_3_5_superderivation_eq_inner D.2

/-- **Corollary 3.5 (Part 3)**: The outer superderivation algebra
$\mathrm{Out}_s(\mathcal{H}^{a,b})$ vanishes (`Subsingleton`). -/
theorem cor_3_5_subsingleton_outerSuperderivation :
    Subsingleton (OuterSuperderivation (quatGrading R a b)) := by
  rw [Submodule.Quotient.subsingleton_iff]
  exact cor_3_5_totalInnerSuperderivationSubmodule_eq_top

end TotalAndOuter

end Papers.arxiv_2511_12555
