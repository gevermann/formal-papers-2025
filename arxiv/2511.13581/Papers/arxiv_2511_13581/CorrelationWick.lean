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

public import Papers.arxiv_2511_13581.HalfFilling
public import Papers.arxiv_2511_13581.PfaffianQMC

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Fock-Space Shiba $|u|$-Invariance, Uniform Density, and Correlation Wick Contractions

Formalizes the exact Fock-space Shiba $|u|$-invariance and Lieb–Loss–McCann Uniform Density
Theorem of Section 4.1 together with the spin-spin and pair-pair correlation operators of
Section 4.3, their Majorana decompositions and four-point Wick contractions (Appendices A.3–A.4),
and their Pfaffian QMC Lie–Trotter limits from Detlef Lehmann, *Thermodynamics of the
Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation*
(`arXiv:2511.13581v1`), proved entirely under standard Lean axioms:

- **Fock-space Clifford subset flips, Shiba $|u|$-invariance, and Uniform Density Theorem**
  (Section 4.1): `majoranaFlipOp`, `shibaUnitary`, `shibaUnitary_conj_hubbardH`,
  `hubbard_partition_neg_u`, `hubbard_energy_neg_u`, `hubbard_energy_abs_u`,
  `particleHoleUnitary`, `particleHoleUnitary_conj_hubbardH`, and `uniform_density_fock`.
- **Correlation observables, Majorana decompositions, Wick polynomials, and PfQMC limits**
  (Section 4.3 & Appendices A.3–A.4): `spinCorrOp`, `pairCorrOp`, `spinCorrBeta`,
  `pairCorrBeta`, `spinCorrOp_eq_majorana`, `pairCorrOp_eq_majorana`,
  `pairCorrOp_ne_eq_majorana`, `pairCorrOp_diag_eq_majorana`, `wick4`, `spinCorrWick`,
  `pairWickTerm1`, `pairWickTerm2`, `pairCorrWick`, `trace_spinCorrOp_fockEvolution_div`,
  `trace_pairCorrOp_fockEvolution_div`, `spinCorrBeta_qmc_tendsto`, and
  `pairCorrBeta_qmc_tendsto`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

local notation:max "CMat " Γ:arg => Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ

private lemma hubbardH_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) :
    hubbardH (Γ := Γ) ε μ r s u = hubbardH0 ε μ r s + hubbardInt u := by rfl

private lemma hubbardH0_zero_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ) :
    hubbardH0 (Γ := Γ) ε 0 0 0 = (Complex.I / 2) • (
      (∑ i : Γ, ∑ j : Γ, ((ε i j - 0 * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) +
          majoranaA (.down, i) * majoranaB (.down, j))) +
      ((0 - 0 : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
      ((0 + 0 : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j))) := by rfl

private lemma grandCanonicalExpect_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (β : ℝ) (H A : FockMat Γ) :
    grandCanonicalExpect β H A =
      Matrix.trace (A * NormedSpace.exp (-(β : ℂ) • H)) /
        Matrix.trace (NormedSpace.exp (-(β : ℂ) • H)) := by rfl

private lemma numberMat_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    numberMat p = createMat p * annihilMat p := by rfl

private lemma fockPartition_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (hs : List (CMat Γ)) :
    fockPartition hs = Matrix.trace (fockEvolution hs) := by rfl

/-! ### 1. Exact Fock-Space Shiba $|u|$-Invariance and Uniform Density Theorem -/

section FockShibaAndUniformDensity

/-- Majorana index subset for the partial Shiba transformation on `P`: flips $b_{j\downarrow}$
on $\Gamma_A$ and $a_{j\downarrow}$ on $\Gamma_B$, fixing spin $\uparrow$. -/
def shibaFlipSet {Γ : Type*} [Fintype Γ] (P : BipartitePartition Γ) :
    Finset (MajoranaIdx Γ) := by
  classical
  exact Finset.univ.filter fun x ↦
    (x.1 = 1 ∧ x.2.1 = .down ∧ P.isA x.2.2) ∨ (x.1 = 0 ∧ x.2.1 = .down ∧ ¬ P.isA x.2.2)

@[simp] theorem mem_shibaFlipSet {Γ : Type*} [Fintype Γ] (P : BipartitePartition Γ)
    (x : MajoranaIdx Γ) :
    x ∈ shibaFlipSet P ↔
      (x.1 = 1 ∧ x.2.1 = .down ∧ P.isA x.2.2) ∨ (x.1 = 0 ∧ x.2.1 = .down ∧ ¬ P.isA x.2.2) := by
  classical simp [shibaFlipSet]

/-- Majorana index subset for the full bipartite particle-hole transformation on `P`: flips
$b_{j\sigma}$ on $\Gamma_A$ and $a_{j\sigma}$ on $\Gamma_B$ for both spins $\sigma$. -/
def particleHoleFlipSet {Γ : Type*} [Fintype Γ] (P : BipartitePartition Γ) :
    Finset (MajoranaIdx Γ) := by
  classical
  exact Finset.univ.filter fun x ↦ (x.1 = 1 ∧ P.isA x.2.2) ∨ (x.1 = 0 ∧ ¬ P.isA x.2.2)

@[simp] theorem mem_particleHoleFlipSet {Γ : Type*} [Fintype Γ] (P : BipartitePartition Γ)
    (x : MajoranaIdx Γ) :
    x ∈ particleHoleFlipSet P ↔ (x.1 = 1 ∧ P.isA x.2.2) ∨ (x.1 = 0 ∧ ¬ P.isA x.2.2) := by
  classical simp [particleHoleFlipSet]

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

private def majoranaListProd (l : List (MajoranaIdx Γ)) : FockMat Γ := (l.map majoranaOp).prod

private lemma majoranaListProd_conjTranspose (l : List (MajoranaIdx Γ)) :
    (majoranaListProd l)ᴴ = majoranaListProd l.reverse := by
  induction l with
  | nil => simp [majoranaListProd]
  | cons y ys ih =>
    simp only [majoranaListProd, List.map_cons, List.prod_cons, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, Matrix.mul_one,
      Matrix.conjTranspose_mul, (majoranaOp_isHermitian y).eq]
    exact congrArg (· * majoranaOp y) ih

private lemma majoranaListProd_mul_reverse (l : List (MajoranaIdx Γ)) :
    majoranaListProd l * majoranaListProd l.reverse = 1 := by
  induction l with
  | nil => simp [majoranaListProd]
  | cons y ys ih =>
    have h1 : majoranaListProd (y :: ys) = majoranaOp y * majoranaListProd ys := by rfl
    have h2 : majoranaListProd (y :: ys).reverse = majoranaListProd ys.reverse * majoranaOp y := by
      simp [majoranaListProd]
    rw [h1, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (majoranaListProd ys), ih, Matrix.one_mul,
      majoranaOp_sq]

private lemma majoranaListProd_conj_majoranaOp {l : List (MajoranaIdx Γ)} (hl : l.Nodup)
    (x : MajoranaIdx Γ) :
    majoranaListProd l * majoranaOp x * majoranaListProd l.reverse =
      (if x ∈ l then -((-1 : ℂ) ^ l.length) else (-1 : ℂ) ^ l.length) • majoranaOp x := by
  induction l with
  | nil => simp [majoranaListProd]
  | cons y ys ih =>
    obtain ⟨hy_notMem, hys⟩ := List.nodup_cons.mp hl
    have hstep : majoranaListProd (y :: ys) * majoranaOp x * majoranaListProd (y :: ys).reverse =
        majoranaOp y * (majoranaListProd ys * majoranaOp x * majoranaListProd ys.reverse) *
          majoranaOp y := by
      have h1 : majoranaListProd (y :: ys) = majoranaOp y * majoranaListProd ys := by rfl
      have h2 : majoranaListProd (y :: ys).reverse =
          majoranaListProd ys.reverse * majoranaOp y := by
        simp [majoranaListProd]
      rw [h1, h2]; simp only [Matrix.mul_assoc]
    rw [hstep, ih hys, Matrix.mul_smul, Matrix.smul_mul]
    by_cases hxy : x = y
    · subst hxy; simp [hy_notMem, pow_succ, majoranaOp_sq]
    · have hswap : majoranaOp y * majoranaOp x * majoranaOp y = -majoranaOp x := by
        rw [majoranaOp_mul_swap (Ne.symm hxy), Matrix.neg_mul, Matrix.mul_assoc, majoranaOp_sq,
          Matrix.mul_one]
      rw [hswap, smul_neg]
      by_cases hmem : x ∈ ys <;> simp [hxy, hmem, pow_succ, neg_smul]

/-- Unitary Clifford product implementing exact sign-flip conjugation on a subset `S` of Majorana
operators: multiplies `S` when `S.card` is even and `Sᶜ` when `S.card` is odd. -/
def majoranaFlipOp (S : Finset (MajoranaIdx Γ)) : FockMat Γ :=
  if Even S.card then (S.toList.map majoranaOp).prod else (Sᶜ.toList.map majoranaOp).prod

theorem majoranaFlipOp_def (S : Finset (MajoranaIdx Γ)) :
    majoranaFlipOp S =
      if Even S.card then (S.toList.map majoranaOp).prod else (Sᶜ.toList.map majoranaOp).prod := by
  rfl

private lemma majoranaFlipList_spec (S : Finset (MajoranaIdx Γ)) :
    ∃ l : List (MajoranaIdx Γ), majoranaFlipOp S = majoranaListProd l ∧ l.Nodup ∧
      ∀ x : MajoranaIdx Γ,
        (if x ∈ l then -((-1 : ℂ) ^ l.length) else (-1 : ℂ) ^ l.length) =
          if x ∈ S then -1 else 1 := by
  by_cases hEven : Even S.card
  · refine ⟨S.toList, by simp [majoranaFlipOp_def, hEven, majoranaListProd], S.nodup_toList,
      fun x ↦ ?_⟩
    simp [Finset.length_toList, Finset.mem_toList, hEven.neg_one_pow]
  · refine ⟨Sᶜ.toList, by simp [majoranaFlipOp_def, hEven, majoranaListProd], Sᶜ.nodup_toList,
      fun x ↦ ?_⟩
    have htot : Even (Fintype.card (MajoranaIdx Γ)) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Spin.card]
      exact ⟨2 * Fintype.card Γ, by ring⟩
    have hOddCompl : Odd Sᶜ.card := by
      rw [← Nat.not_even_iff_odd]; intro hEC
      exact hEven ((Nat.even_add.mp (by rwa [Finset.card_add_card_compl])).mpr hEC)
    by_cases hx : x ∈ S <;>
      simp [Finset.length_toList, Finset.mem_toList, hOddCompl.neg_one_pow, hx]

theorem majoranaFlipOp_mul_inv (S : Finset (MajoranaIdx Γ)) :
    majoranaFlipOp S * (majoranaFlipOp S)⁻¹ = 1 := by
  obtain ⟨l, hl, _, _⟩ := majoranaFlipList_spec S
  have hU : majoranaFlipOp S * (majoranaFlipOp S)ᴴ = 1 := by
    rw [hl, majoranaListProd_conjTranspose, majoranaListProd_mul_reverse]
  rw [Matrix.inv_eq_right_inv hU, hU]

theorem inv_mul_majoranaFlipOp (S : Finset (MajoranaIdx Γ)) :
    (majoranaFlipOp S)⁻¹ * majoranaFlipOp S = 1 := by
  obtain ⟨l, hl, _, _⟩ := majoranaFlipList_spec S
  have hU : majoranaFlipOp S * (majoranaFlipOp S)ᴴ = 1 := by
    rw [hl, majoranaListProd_conjTranspose, majoranaListProd_mul_reverse]
  rw [Matrix.inv_eq_right_inv hU, hl, majoranaListProd_conjTranspose]
  simpa using majoranaListProd_mul_reverse l.reverse

/-- Exact Clifford subset sign-flip conjugation on `FockMat Γ`: conjugates `majoranaOp x` to
`-majoranaOp x` for `x ∈ S` and `+majoranaOp x` for `x ∉ S`. -/
theorem majoranaFlipOp_conj_majoranaOp (S : Finset (MajoranaIdx Γ)) (x : MajoranaIdx Γ) :
    majoranaFlipOp S * majoranaOp x * (majoranaFlipOp S)⁻¹ =
      if x ∈ S then -majoranaOp x else majoranaOp x := by
  obtain ⟨l, hl, hnodup, hsign⟩ := majoranaFlipList_spec S
  have hU : majoranaFlipOp S * (majoranaFlipOp S)ᴴ = 1 := by
    rw [hl, majoranaListProd_conjTranspose, majoranaListProd_mul_reverse]
  rw [Matrix.inv_eq_right_inv hU, hl, majoranaListProd_conjTranspose,
    majoranaListProd_conj_majoranaOp hnodup x, hsign x]
  by_cases hx : x ∈ S <;> simp [hx]

private lemma conj_mul_of_inv_mul {U : FockMat Γ} (hU₂ : U⁻¹ * U = 1) (A B : FockMat Γ) :
    U * (A * B) * U⁻¹ = (U * A * U⁻¹) * (U * B * U⁻¹) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹ U, hU₂, Matrix.one_mul]

private lemma majoranaFlipOp_conj_mul (S : Finset (MajoranaIdx Γ)) (A B : FockMat Γ) :
    majoranaFlipOp S * (A * B) * (majoranaFlipOp S)⁻¹ =
      (majoranaFlipOp S * A * (majoranaFlipOp S)⁻¹) *
        (majoranaFlipOp S * B * (majoranaFlipOp S)⁻¹) :=
  conj_mul_of_inv_mul (inv_mul_majoranaFlipOp S) A B

private lemma majorana4_reorder (j : Γ) :
    majoranaA (Γ := Γ) (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) *
        majoranaB (.down, j) =
      -(majoranaA (.up, j) * majoranaB (.up, j) *
        (majoranaA (.down, j) * majoranaB (.down, j))) := by
  have hsw :=
    eq_neg_of_add_eq_zero_left (majoranaA_majoranaB_anticomm (Γ := Γ) (.down, j) (.up, j))
  calc majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j)
      = majoranaA (.up, j) * (majoranaA (.down, j) * majoranaB (.up, j)) *
          majoranaB (.down, j) := by simp only [Matrix.mul_assoc]
    _ = -(majoranaA (.up, j) * majoranaB (.up, j) *
          (majoranaA (.down, j) * majoranaB (.down, j))) := by
        rw [hsw, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]

private lemma trace_conj_of_inv_mul {U : FockMat Γ} (hU₂ : U⁻¹ * U = 1) (X : FockMat Γ) :
    Matrix.trace (U * X * U⁻¹) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm (U * X) U⁻¹, ← Matrix.mul_assoc, hU₂, Matrix.one_mul]

private lemma grandCanonicalExpect_conj_of_mul_inv {U H₁ H₂ : FockMat Γ}
    (hU₁ : U * U⁻¹ = 1) (hU₂ : U⁻¹ * U = 1) (hH : U * H₁ * U⁻¹ = H₂)
    (β : ℝ) (A : FockMat Γ) :
    grandCanonicalExpect β H₂ (U * A * U⁻¹) = grandCanonicalExpect β H₁ A ∧
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • H₂)) =
      Matrix.trace (NormedSpace.exp (-(β : ℂ) • H₁)) := by
  have hu : IsUnit U := IsUnit.of_mul_eq_one U⁻¹ hU₁
  have hexp : NormedSpace.exp (-(β : ℂ) • H₂) = U * NormedSpace.exp (-(β : ℂ) • H₁) * U⁻¹ := by
    rw [show -(β : ℂ) • H₂ = U * (-(β : ℂ) • H₁) * U⁻¹ by
      rw [← hH, Matrix.mul_smul, Matrix.smul_mul], Matrix.exp_conj U (-(β : ℂ) • H₁) hu]
  have htrZ : Matrix.trace (NormedSpace.exp (-(β : ℂ) • H₂)) =
      Matrix.trace (NormedSpace.exp (-(β : ℂ) • H₁)) := by
    rw [hexp, trace_conj_of_inv_mul hU₂]
  refine ⟨?_, htrZ⟩
  rw [grandCanonicalExpect_eq, grandCanonicalExpect_eq, htrZ, hexp]
  congr 1
  have hprod : (U * A * U⁻¹) * (U * NormedSpace.exp (-(β : ℂ) • H₁) * U⁻¹) =
      U * (A * NormedSpace.exp (-(β : ℂ) • H₁)) * U⁻¹ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹ U, hU₂, Matrix.one_mul]
  rw [hprod, trace_conj_of_inv_mul hU₂]

private lemma conj_hubbardH0_of_hop (U : FockMat Γ) (P : BipartitePartition Γ)
    {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε)
    (hhop : ∀ (σ : Spin) {i j : Γ}, ¬ (P.isA i ↔ P.isA j) →
      U * (majoranaA (σ, i) * majoranaB (σ, j)) * U⁻¹ =
        majoranaA (σ, i) * majoranaB (σ, j)) :
    U * hubbardH0 ε 0 0 0 * U⁻¹ = hubbardH0 ε 0 0 0 := by
  rw [hubbardH0_zero_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [sub_self, add_zero, Complex.ofReal_zero, zero_smul, zero_mul, sub_zero,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  classical
  by_cases hij : P.isA i ↔ P.isA j
  · simp [hε_off i j hij]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      hhop .up hij, hhop .down hij]

private lemma conj_hubbardInt_of_sign {U : FockMat Γ} (hU₂ : U⁻¹ * U = 1) (s : ℂ) (u : ℝ)
    (hup : ∀ j : Γ, U * (majoranaA (.up, j) * majoranaB (.up, j)) * U⁻¹ =
      s • (majoranaA (.up, j) * majoranaB (.up, j)))
    (hdn : ∀ j : Γ, U * (majoranaA (.down, j) * majoranaB (.down, j)) * U⁻¹ =
      -(majoranaA (.down, j) * majoranaB (.down, j))) :
    U * hubbardInt u * U⁻¹ = (-s) • hubbardInt u := by
  rw [hubbardInt_eq_majorana u, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    smul_comm (-s)]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majorana4_reorder j, Matrix.mul_neg, Matrix.neg_mul, conj_mul_of_inv_mul hU₂,
    hup j, hdn j, Matrix.smul_mul, Matrix.mul_neg, smul_neg, neg_neg, neg_smul, smul_neg,
    neg_neg]

/-- Partial Shiba unitary operator on `FockMat Γ` mapping $u \mapsto -u$ at half-filling. -/
def shibaUnitary (P : BipartitePartition Γ) : FockMat Γ := majoranaFlipOp (shibaFlipSet P)

theorem shibaUnitary_def (P : BipartitePartition Γ) :
    shibaUnitary P = majoranaFlipOp (shibaFlipSet P) := by rfl

theorem shibaUnitary_mul_inv (P : BipartitePartition Γ) :
    shibaUnitary P * (shibaUnitary P)⁻¹ = 1 := majoranaFlipOp_mul_inv (shibaFlipSet P)

theorem inv_mul_shibaUnitary (P : BipartitePartition Γ) :
    (shibaUnitary P)⁻¹ * shibaUnitary P = 1 := inv_mul_majoranaFlipOp (shibaFlipSet P)

private lemma shibaUnitary_conj_upAB (P : BipartitePartition Γ) (i j : Γ) :
    shibaUnitary P * (majoranaA (.up, i) * majoranaB (.up, j)) * (shibaUnitary P)⁻¹ =
      majoranaA (.up, i) * majoranaB (.up, j) := by
  rw [shibaUnitary_def, majoranaFlipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
    majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
  simp

private lemma shibaUnitary_conj_downAB_same (P : BipartitePartition Γ) (j : Γ) :
    shibaUnitary P * (majoranaA (.down, j) * majoranaB (.down, j)) * (shibaUnitary P)⁻¹ =
      -(majoranaA (.down, j) * majoranaB (.down, j)) := by
  rw [shibaUnitary_def, majoranaFlipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
    majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
  classical by_cases hj : P.isA j <;> simp [hj]

private lemma shibaUnitary_conj_downAB_off (P : BipartitePartition Γ) {i j : Γ}
    (hij : ¬ (P.isA i ↔ P.isA j)) :
    shibaUnitary P * (majoranaA (.down, i) * majoranaB (.down, j)) * (shibaUnitary P)⁻¹ =
      majoranaA (.down, i) * majoranaB (.down, j) := by
  rw [shibaUnitary_def, majoranaFlipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
    majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
  classical by_cases hi : P.isA i <;> by_cases hj : P.isA j <;> simp_all

/-- Exact Fock-space partial Shiba conjugation of the half-filling Hubbard Hamiltonian:
$U_{\mathrm{Shiba}} H(\varepsilon, 0, 0, 0, u) U_{\mathrm{Shiba}}^{-1} =
H(\varepsilon, 0, 0, 0, -u)$ for any bipartite hopping matrix $\varepsilon$. -/
theorem shibaUnitary_conj_hubbardH (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u : ℝ) :
    shibaUnitary P * hubbardH ε 0 0 0 u * (shibaUnitary P)⁻¹ = hubbardH ε 0 0 0 (-u) := by
  have hH0 := conj_hubbardH0_of_hop (shibaUnitary P) P hε_off fun σ i j hij ↦ by
    cases σ
    · exact shibaUnitary_conj_upAB P i j
    · exact shibaUnitary_conj_downAB_off P hij
  have hInt := conj_hubbardInt_of_sign (inv_mul_shibaUnitary P) 1 u
    (fun j ↦ by rw [one_smul]; exact shibaUnitary_conj_upAB P j j)
    (shibaUnitary_conj_downAB_same P)
  have hIntNeg : (-1 : ℂ) • hubbardInt (Γ := Γ) u = hubbardInt (-u) := by
    rw [hubbardInt_eq_majorana u, hubbardInt_eq_majorana (-u), Complex.ofReal_neg, neg_div,
      neg_smul, neg_smul, one_smul]
  rw [hubbardH_eq, hubbardH_eq, Matrix.mul_add, Matrix.add_mul, hH0, hInt, hIntNeg]

/-- Exact Fock-space partition function $|u|$-invariance at half-filling on a bipartite lattice. -/
theorem hubbard_partition_neg_u (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (β u : ℝ) :
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH ε 0 0 0 (-u))) =
      Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH ε 0 0 0 u)) :=
  (grandCanonicalExpect_conj_of_mul_inv (shibaUnitary_mul_inv P) (inv_mul_shibaUnitary P)
    (shibaUnitary_conj_hubbardH P hε_off u) β 1).2

/-- Exact Fock-space grand canonical energy $u \mapsto -u$ invariance at half-filling. -/
theorem hubbard_energy_neg_u (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (β u : ℝ) :
    grandCanonicalExpect β (hubbardH ε 0 0 0 (-u)) (hubbardH ε 0 0 0 (-u)) =
      grandCanonicalExpect β (hubbardH ε 0 0 0 u) (hubbardH ε 0 0 0 u) := by
  have h := (grandCanonicalExpect_conj_of_mul_inv (shibaUnitary_mul_inv P) (inv_mul_shibaUnitary P)
    (shibaUnitary_conj_hubbardH P hε_off u) β (hubbardH ε 0 0 0 u)).1
  rwa [shibaUnitary_conj_hubbardH P hε_off u] at h

/-- Exact Fock-space grand canonical energy $|u|$-invariance at half-filling. -/
theorem hubbard_energy_abs_u (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (β u : ℝ) :
    grandCanonicalExpect β (hubbardH ε 0 0 0 u) (hubbardH ε 0 0 0 u) =
      grandCanonicalExpect β (hubbardH ε 0 0 0 |u|) (hubbardH ε 0 0 0 |u|) := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, hubbard_energy_neg_u P hε_off β u]

/-- Full bipartite particle-hole unitary operator on `FockMat Γ`. -/
def particleHoleUnitary (P : BipartitePartition Γ) : FockMat Γ :=
  majoranaFlipOp (particleHoleFlipSet P)

theorem particleHoleUnitary_def (P : BipartitePartition Γ) :
    particleHoleUnitary P = majoranaFlipOp (particleHoleFlipSet P) := by rfl

theorem particleHoleUnitary_mul_inv (P : BipartitePartition Γ) :
    particleHoleUnitary P * (particleHoleUnitary P)⁻¹ = 1 :=
  majoranaFlipOp_mul_inv (particleHoleFlipSet P)

theorem inv_mul_particleHoleUnitary (P : BipartitePartition Γ) :
    (particleHoleUnitary P)⁻¹ * particleHoleUnitary P = 1 :=
  inv_mul_majoranaFlipOp (particleHoleFlipSet P)

theorem particleHoleUnitary_conj_majoranaAB (P : BipartitePartition Γ) (σ : Spin) (j : Γ) :
    particleHoleUnitary P * (majoranaA (σ, j) * majoranaB (σ, j)) * (particleHoleUnitary P)⁻¹ =
      -(majoranaA (σ, j) * majoranaB (σ, j)) := by
  rw [particleHoleUnitary_def, majoranaFlipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
    majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
  classical by_cases hj : P.isA j <;> simp [hj]

private lemma particleHoleUnitary_conj_hop (P : BipartitePartition Γ) (σ : Spin) {i j : Γ}
    (hij : ¬ (P.isA i ↔ P.isA j)) :
    particleHoleUnitary P * (majoranaA (σ, i) * majoranaB (σ, j)) * (particleHoleUnitary P)⁻¹ =
      majoranaA (σ, i) * majoranaB (σ, j) := by
  rw [particleHoleUnitary_def, majoranaFlipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
    majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
  classical by_cases hi : P.isA i <;> by_cases hj : P.isA j <;> simp_all

/-- Full bipartite particle-hole symmetry preserves $H(\varepsilon, 0, 0, 0, u)$ for every
coupling $u \in \mathbb{R}$. -/
theorem particleHoleUnitary_conj_hubbardH (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (u : ℝ) :
    particleHoleUnitary P * hubbardH ε 0 0 0 u * (particleHoleUnitary P)⁻¹ =
      hubbardH ε 0 0 0 u := by
  have hH0 := conj_hubbardH0_of_hop (particleHoleUnitary P) P hε_off
    (fun σ _ _ hij ↦ particleHoleUnitary_conj_hop P σ hij)
  have hInt := conj_hubbardInt_of_sign (inv_mul_particleHoleUnitary P) (-1) u
    (fun j ↦ by rw [neg_one_smul]; exact particleHoleUnitary_conj_majoranaAB P .up j)
    (particleHoleUnitary_conj_majoranaAB P .down)
  rw [neg_neg, one_smul] at hInt
  rw [hubbardH_eq, Matrix.mul_add, Matrix.add_mul, hH0, hInt]

/-- Exact Fock-space Lieb–Loss–McCann uniform density identity: at half-filling $\mu = r = s = 0$
on any bipartite lattice `P` with `P.IsOffMatrix ε`, $\langle n_{j\sigma} \rangle_\beta = 1 / 2$
for all $\beta, u \in \mathbb{R}$, $\sigma$, and $j$. -/
theorem uniform_density_fock (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_off : P.IsOffMatrix ε) (β u : ℝ) (σ : Spin) (j : Γ) :
    grandCanonicalExpect β (hubbardH ε 0 0 0 u) (numberMat (σ, j)) = (1 / 2 : ℂ) := by
  set H := hubbardH ε 0 0 0 u
  set A := majoranaA (σ, j) * majoranaB (σ, j)
  have hZ : Matrix.trace (NormedSpace.exp (-(β : ℂ) • H)) ≠ 0 :=
    trace_exp_neg_beta_hubbardH_ne_zero ε 0 0 0 u β
  have hsym := (grandCanonicalExpect_conj_of_mul_inv (particleHoleUnitary_mul_inv P)
    (inv_mul_particleHoleUnitary P) (particleHoleUnitary_conj_hubbardH P hε_off u) β A).1
  rw [particleHoleUnitary_conj_majoranaAB P σ j] at hsym
  have hneg : grandCanonicalExpect β H (-A) = -grandCanonicalExpect β H A := by
    rw [grandCanonicalExpect_eq, grandCanonicalExpect_eq, Matrix.neg_mul, Matrix.trace_neg,
      neg_div]
  have hA0 : grandCanonicalExpect β H A = 0 := by
    rw [hneg] at hsym
    exact smul_right_injective ℂ (by norm_num : (2 : ℂ) ≠ 0)
      (by simp only [two_smul, smul_zero]; linear_combination -hsym)
  rw [numberMat_eq_majorana (σ, j), grandCanonicalExpect_eq, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    add_div, smul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc, div_self hZ]
  change (Complex.I / 2) * grandCanonicalExpect β H A + 2⁻¹ * 1 = 1 / 2
  rw [hA0]; norm_num

end FockShibaAndUniformDensity

/-! ### 2. Spin-Spin & Pair-Pair Operators, Majorana Decompositions, and Wick Contractions -/

section WickPolynomials

/-- Four-point Wick contraction polynomial in the rescaled correlation matrix $G = i G_k$. -/
def wick4 {Γ : Type*} (G : CMat Γ) (w x y z : MajoranaIdx Γ) : ℂ :=
  -(G w x * G y z - G w y * G x z + G w z * G x y)

theorem wick4_def {Γ : Type*} (G : CMat Γ) (w x y z : MajoranaIdx Γ) :
    wick4 G w x y z = -(G w x * G y z - G w y * G x z + G w z * G x y) := by rfl

/-- Spin-spin Wick polynomial $C_{\mathrm{spin}}(G; i, j)$ on a $4|\Gamma| \times 4|\Gamma|$
matrix `G`. -/
def spinCorrWick {Γ : Type*} [DecidableEq Γ] (G : CMat Γ) (i j : Γ) : ℂ :=
  if i = j then
    (1 / 2 : ℂ) - (1 / 2 : ℂ) * (G (0, .up, j) (1, .up, j) * G (0, .down, j) (1, .down, j) -
      G (0, .up, j) (0, .down, j) * G (1, .up, j) (1, .down, j) -
      G (0, .up, j) (1, .down, j) * G (0, .down, j) (1, .up, j))
  else
    (1 / 4 : ℂ) * (
      (G (0, .up, i) (1, .up, i) * G (0, .up, j) (1, .up, j) -
        G (0, .up, i) (0, .up, j) * G (1, .up, i) (1, .up, j) -
        G (0, .up, i) (1, .up, j) * G (0, .up, j) (1, .up, i)) +
      (G (0, .down, i) (1, .down, i) * G (0, .down, j) (1, .down, j) -
        G (0, .down, i) (0, .down, j) * G (1, .down, i) (1, .down, j) -
        G (0, .down, i) (1, .down, j) * G (0, .down, j) (1, .down, i)) -
      (G (0, .up, i) (1, .up, i) * G (0, .down, j) (1, .down, j) -
        G (0, .up, i) (0, .down, j) * G (1, .up, i) (1, .down, j) -
        G (0, .up, i) (1, .down, j) * G (0, .down, j) (1, .up, i)) -
      (G (0, .down, i) (1, .down, i) * G (0, .up, j) (1, .up, j) -
        G (0, .down, i) (0, .up, j) * G (1, .down, i) (1, .up, j) -
        G (0, .down, i) (1, .up, j) * G (0, .up, j) (1, .down, i)))

@[simp] theorem spinCorrWick_diag {Γ : Type*} [DecidableEq Γ] (G : CMat Γ) (j : Γ) :
    spinCorrWick G j j =
      (1 / 2 : ℂ) - (1 / 2 : ℂ) * (G (0, .up, j) (1, .up, j) * G (0, .down, j) (1, .down, j) -
        G (0, .up, j) (0, .down, j) * G (1, .up, j) (1, .down, j) -
        G (0, .up, j) (1, .down, j) * G (0, .down, j) (1, .up, j)) := by simp [spinCorrWick]

@[simp] theorem spinCorrWick_ne {Γ : Type*} [DecidableEq Γ] (G : CMat Γ) {i j : Γ} (hij : i ≠ j) :
    spinCorrWick G i j =
      (1 / 4 : ℂ) * (
        (G (0, .up, i) (1, .up, i) * G (0, .up, j) (1, .up, j) -
          G (0, .up, i) (0, .up, j) * G (1, .up, i) (1, .up, j) -
          G (0, .up, i) (1, .up, j) * G (0, .up, j) (1, .up, i)) +
        (G (0, .down, i) (1, .down, i) * G (0, .down, j) (1, .down, j) -
          G (0, .down, i) (0, .down, j) * G (1, .down, i) (1, .down, j) -
          G (0, .down, i) (1, .down, j) * G (0, .down, j) (1, .down, i)) -
        (G (0, .up, i) (1, .up, i) * G (0, .down, j) (1, .down, j) -
          G (0, .up, i) (0, .down, j) * G (1, .up, i) (1, .down, j) -
          G (0, .up, i) (1, .down, j) * G (0, .down, j) (1, .up, i)) -
        (G (0, .down, i) (1, .down, i) * G (0, .up, j) (1, .up, j) -
          G (0, .down, i) (0, .up, j) * G (1, .down, i) (1, .up, j) -
          G (0, .down, i) (1, .up, j) * G (0, .up, j) (1, .down, i))) := by
  simp [spinCorrWick, hij]

/-- Eight-term Wick polynomial `term_1` for the pair-pair correlation at $i \ne j$. -/
def pairWickTerm1 {Γ : Type*} (G : CMat Γ) (i j : Γ) : ℂ :=
  wick4 G (0, .up, i) (0, .down, i) (0, .up, j) (0, .down, j) +
  wick4 G (1, .up, i) (1, .down, i) (1, .up, j) (1, .down, j) -
  wick4 G (0, .up, i) (0, .down, i) (1, .up, j) (1, .down, j) -
  wick4 G (0, .up, j) (0, .down, j) (1, .up, i) (1, .down, i) -
  wick4 G (0, .up, i) (0, .up, j) (1, .down, i) (1, .down, j) -
  wick4 G (0, .down, i) (0, .down, j) (1, .up, i) (1, .up, j) +
  wick4 G (0, .up, i) (0, .down, j) (1, .down, i) (1, .up, j) +
  wick4 G (0, .down, i) (0, .up, j) (1, .up, i) (1, .down, j)

theorem pairWickTerm1_def {Γ : Type*} (G : CMat Γ) (i j : Γ) :
    pairWickTerm1 G i j =
      wick4 G (0, .up, i) (0, .down, i) (0, .up, j) (0, .down, j) +
      wick4 G (1, .up, i) (1, .down, i) (1, .up, j) (1, .down, j) -
      wick4 G (0, .up, i) (0, .down, i) (1, .up, j) (1, .down, j) -
      wick4 G (0, .up, j) (0, .down, j) (1, .up, i) (1, .down, i) -
      wick4 G (0, .up, i) (0, .up, j) (1, .down, i) (1, .down, j) -
      wick4 G (0, .down, i) (0, .down, j) (1, .up, i) (1, .up, j) +
      wick4 G (0, .up, i) (0, .down, j) (1, .down, i) (1, .up, j) +
      wick4 G (0, .down, i) (0, .up, j) (1, .up, i) (1, .down, j) := by rfl

/-- Eight-term Wick polynomial `term_2` for the pair-pair correlation at $i \ne j$. -/
def pairWickTerm2 {Γ : Type*} (G : CMat Γ) (i j : Γ) : ℂ :=
  wick4 G (0, .up, i) (0, .down, i) (0, .up, j) (1, .down, j) +
  wick4 G (0, .down, j) (1, .up, j) (1, .up, i) (1, .down, i) -
  wick4 G (0, .up, j) (1, .down, j) (1, .up, i) (1, .down, i) -
  wick4 G (0, .up, i) (0, .down, i) (0, .down, j) (1, .up, j) -
  wick4 G (0, .up, j) (0, .down, j) (0, .up, i) (1, .down, i) -
  wick4 G (0, .down, i) (1, .up, i) (1, .up, j) (1, .down, j) +
  wick4 G (0, .up, j) (0, .down, j) (0, .down, i) (1, .up, i) +
  wick4 G (0, .up, i) (1, .down, i) (1, .up, j) (1, .down, j)

theorem pairWickTerm2_def {Γ : Type*} (G : CMat Γ) (i j : Γ) :
    pairWickTerm2 G i j =
      wick4 G (0, .up, i) (0, .down, i) (0, .up, j) (1, .down, j) +
      wick4 G (0, .down, j) (1, .up, j) (1, .up, i) (1, .down, i) -
      wick4 G (0, .up, j) (1, .down, j) (1, .up, i) (1, .down, i) -
      wick4 G (0, .up, i) (0, .down, i) (0, .down, j) (1, .up, j) -
      wick4 G (0, .up, j) (0, .down, j) (0, .up, i) (1, .down, i) -
      wick4 G (0, .down, i) (1, .up, i) (1, .up, j) (1, .down, j) +
      wick4 G (0, .up, j) (0, .down, j) (0, .down, i) (1, .up, i) +
      wick4 G (0, .up, i) (1, .down, i) (1, .up, j) (1, .down, j) := by rfl

/-- Pair-pair Wick polynomial $C_{\mathrm{pair}}(G; i, j)$ on a $4|\Gamma| \times 4|\Gamma|$
matrix `G`. -/
def pairCorrWick {Γ : Type*} [DecidableEq Γ] (G : CMat Γ) (i j : Γ) : ℂ :=
  if i = j then
    -(1 / 4 : ℂ) * (G (0, .up, j) (0, .down, j) * G (1, .up, j) (1, .down, j) -
        G (0, .up, j) (1, .up, j) * G (0, .down, j) (1, .down, j) +
        G (0, .up, j) (1, .down, j) * G (0, .down, j) (1, .up, j)) +
      (1 / 4 : ℂ) * (G (0, .up, j) (1, .up, j) + G (0, .down, j) (1, .down, j)) + (1 / 4 : ℂ)
  else
    -(1 / 16 : ℂ) * pairWickTerm1 G i j - (Complex.I / 16) * pairWickTerm2 G i j

@[simp] theorem pairCorrWick_diag {Γ : Type*} [DecidableEq Γ] (G : CMat Γ) (j : Γ) :
    pairCorrWick G j j =
      -(1 / 4 : ℂ) * (G (0, .up, j) (0, .down, j) * G (1, .up, j) (1, .down, j) -
          G (0, .up, j) (1, .up, j) * G (0, .down, j) (1, .down, j) +
          G (0, .up, j) (1, .down, j) * G (0, .down, j) (1, .up, j)) +
        (1 / 4 : ℂ) * (G (0, .up, j) (1, .up, j) + G (0, .down, j) (1, .down, j)) +
        (1 / 4 : ℂ) := by simp [pairCorrWick]

@[simp] theorem pairCorrWick_ne {Γ : Type*} [DecidableEq Γ] (G : CMat Γ) {i j : Γ} (hij : i ≠ j) :
    pairCorrWick G i j =
      -(1 / 16 : ℂ) * pairWickTerm1 G i j - (Complex.I / 16) * pairWickTerm2 G i j := by
  simp [pairCorrWick, hij]

end WickPolynomials

section CorrelationOperatorsAndWick

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Fock-space spin-spin correlation observable $(n_{i\uparrow} - n_{i\downarrow})
(n_{j\uparrow} - n_{j\downarrow})$. -/
def spinCorrOp (i j : Γ) : FockMat Γ :=
  (numberMat (.up, i) - numberMat (.down, i)) * (numberMat (.up, j) - numberMat (.down, j))

theorem spinCorrOp_def (i j : Γ) :
    spinCorrOp i j =
      (numberMat (.up, i) - numberMat (.down, i)) *
        (numberMat (.up, j) - numberMat (.down, j)) := by rfl

/-- Fock-space singlet pair-pair correlation observable
$c_{i\uparrow}^+ c_{i\downarrow}^+ c_{j\downarrow} c_{j\uparrow}$. -/
def pairCorrOp (i j : Γ) : FockMat Γ :=
  createMat (.up, i) * createMat (.down, i) * annihilMat (.down, j) * annihilMat (.up, j)

theorem pairCorrOp_def (i j : Γ) :
    pairCorrOp i j =
      createMat (.up, i) * createMat (.down, i) * annihilMat (.down, j) *
        annihilMat (.up, j) := by rfl

/-- Grand canonical spin-spin correlation function $C_{\mathrm{spin}}(i, j)$. -/
def spinCorrBeta (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (i j : Γ) : ℂ :=
  grandCanonicalExpect β (hubbardH ε μ r s u) (spinCorrOp i j)

theorem spinCorrBeta_def (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (i j : Γ) :
    spinCorrBeta ε μ r s u β i j =
      grandCanonicalExpect β (hubbardH ε μ r s u) (spinCorrOp i j) := by rfl

/-- Grand canonical pair-pair correlation function $C_{\mathrm{pair}}(i, j)$. -/
def pairCorrBeta (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (i j : Γ) : ℂ :=
  grandCanonicalExpect β (hubbardH ε μ r s u) (pairCorrOp i j)

theorem pairCorrBeta_def (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (i j : Γ) :
    pairCorrBeta ε μ r s u β i j =
      grandCanonicalExpect β (hubbardH ε μ r s u) (pairCorrOp i j) := by rfl

/-- Majorana operator decomposition of the spin-spin observable. -/
theorem spinCorrOp_eq_majorana (i j : Γ) :
    spinCorrOp i j =
      -(1 / 4 : ℂ) • ((majoranaA (.up, i) * majoranaB (.up, i) -
          majoranaA (.down, i) * majoranaB (.down, i)) *
        (majoranaA (.up, j) * majoranaB (.up, j) -
          majoranaA (.down, j) * majoranaB (.down, j))) := by
  have hdiff : ∀ x : Γ, numberMat (Γ := Γ) (.up, x) - numberMat (.down, x) =
      (Complex.I / 2) • (majoranaA (.up, x) * majoranaB (.up, x) -
        majoranaA (.down, x) * majoranaB (.down, x)) := fun x ↦ by
    rw [numberMat_eq_majorana, numberMat_eq_majorana, add_sub_add_right_eq_sub, smul_sub]
  have hc : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [spinCorrOp_def, hdiff i, hdiff j, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, neg_smul]

/-- Majorana expansion of $c_{i\uparrow}^+ c_{i\downarrow}^+$. -/
theorem createMat_pair_eq_majorana (i : Γ) :
    createMat (Γ := Γ) (.up, i) * createMat (.down, i) =
      (1 / 4 : ℂ) • ((majoranaA (.up, i) * majoranaA (.down, i) -
          majoranaB (.up, i) * majoranaB (.down, i)) -
        Complex.I • (majoranaA (.up, i) * majoranaB (.down, i) -
          majoranaA (.down, i) * majoranaB (.up, i))) := by
  have hba :=
    eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm (Γ := Γ) (.down, i) (.up, i))
  rw [createMat_eq_majorana, createMat_eq_majorana, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (2⁻¹ : ℂ) * 2⁻¹ = 1 / 4 by norm_num]
  congr 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, hba, smul_neg,
    smul_sub]
  abel

/-- Majorana expansion of $c_{j\downarrow} c_{j\uparrow}$. -/
theorem annihilMat_pair_eq_majorana (j : Γ) :
    annihilMat (Γ := Γ) (.down, j) * annihilMat (.up, j) =
      (1 / 4 : ℂ) • (-(majoranaA (.up, j) * majoranaA (.down, j) -
          majoranaB (.up, j) * majoranaB (.down, j)) -
        Complex.I • (majoranaA (.up, j) * majoranaB (.down, j) -
          majoranaA (.down, j) * majoranaB (.up, j))) := by
  have haa : majoranaA (Γ := Γ) (.down, j) * majoranaA (.up, j) =
      -(majoranaA (.up, j) * majoranaA (.down, j)) :=
    majoranaOp_mul_swap (x := (0, .down, j)) (y := (0, .up, j)) (by simp)
  have hbb : majoranaB (Γ := Γ) (.down, j) * majoranaB (.up, j) =
      -(majoranaB (.up, j) * majoranaB (.down, j)) :=
    majoranaOp_mul_swap (x := (1, .down, j)) (y := (1, .up, j)) (by simp)
  have hba :=
    eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm (Γ := Γ) (.up, j) (.down, j))
  rw [annihilMat_eq_majorana, annihilMat_eq_majorana, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (2⁻¹ : ℂ) * 2⁻¹ = 1 / 4 by norm_num]
  congr 1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, haa, hbb, hba,
    smul_neg, smul_sub]
  abel

/-- Eight-monomial Majorana operator sum `term_1` in `pairCorrOp i j`. -/
def pairOpTerm1 (i j : Γ) : FockMat Γ :=
  majoranaA (.up, i) * majoranaA (.down, i) * majoranaA (.up, j) * majoranaA (.down, j) +
  majoranaB (.up, i) * majoranaB (.down, i) * majoranaB (.up, j) * majoranaB (.down, j) -
  majoranaA (.up, i) * majoranaA (.down, i) * majoranaB (.up, j) * majoranaB (.down, j) -
  majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, i) * majoranaB (.down, i) -
  majoranaA (.up, i) * majoranaA (.up, j) * majoranaB (.down, i) * majoranaB (.down, j) -
  majoranaA (.down, i) * majoranaA (.down, j) * majoranaB (.up, i) * majoranaB (.up, j) +
  majoranaA (.up, i) * majoranaA (.down, j) * majoranaB (.down, i) * majoranaB (.up, j) +
  majoranaA (.down, i) * majoranaA (.up, j) * majoranaB (.up, i) * majoranaB (.down, j)

/-- Unreordered eight-monomial Majorana operator sum `term_2` for general sites $i, j$. -/
def pairOpTerm2Raw (i j : Γ) : FockMat Γ :=
  majoranaA (.up, i) * majoranaA (.down, i) * majoranaA (.up, j) * majoranaB (.down, j) +
  majoranaB (.up, i) * majoranaB (.down, i) * majoranaA (.down, j) * majoranaB (.up, j) -
  majoranaB (.up, i) * majoranaB (.down, i) * majoranaA (.up, j) * majoranaB (.down, j) -
  majoranaA (.up, i) * majoranaA (.down, i) * majoranaA (.down, j) * majoranaB (.up, j) -
  majoranaA (.up, i) * majoranaB (.down, i) * majoranaA (.up, j) * majoranaA (.down, j) -
  majoranaA (.down, i) * majoranaB (.up, i) * majoranaB (.up, j) * majoranaB (.down, j) +
  majoranaA (.down, i) * majoranaB (.up, i) * majoranaA (.up, j) * majoranaA (.down, j) +
  majoranaA (.up, i) * majoranaB (.down, i) * majoranaB (.up, j) * majoranaB (.down, j)

/-- Right-ordered eight-monomial Majorana operator sum `term_2` for $i \ne j$. -/
def pairOpTerm2 (i j : Γ) : FockMat Γ :=
  majoranaA (.up, i) * majoranaA (.down, i) * majoranaA (.up, j) * majoranaB (.down, j) +
  majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.up, i) * majoranaB (.down, i) -
  majoranaA (.up, j) * majoranaB (.down, j) * majoranaB (.up, i) * majoranaB (.down, i) -
  majoranaA (.up, i) * majoranaA (.down, i) * majoranaA (.down, j) * majoranaB (.up, j) -
  majoranaA (.up, j) * majoranaA (.down, j) * majoranaA (.up, i) * majoranaB (.down, i) -
  majoranaA (.down, i) * majoranaB (.up, i) * majoranaB (.up, j) * majoranaB (.down, j) +
  majoranaA (.up, j) * majoranaA (.down, j) * majoranaA (.down, i) * majoranaB (.up, i) +
  majoranaA (.up, i) * majoranaB (.down, i) * majoranaB (.up, j) * majoranaB (.down, j)

private lemma majoranaB_swap_majoranaA (p q : SpinSite Γ) :
    majoranaB p * majoranaA q = -(majoranaA q * majoranaB p) :=
  eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm q p)

private lemma swap_mid_ba (w x y z : SpinSite Γ) :
    majoranaA w * majoranaB x * majoranaA y * majoranaB z =
      -(majoranaA w * majoranaA y * majoranaB x * majoranaB z) := by
  calc majoranaA w * majoranaB x * majoranaA y * majoranaB z
      = majoranaA w * (majoranaB x * majoranaA y) * majoranaB z := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [majoranaB_swap_majoranaA, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]

private lemma majoranaOp_pair_comm_pair {w x y z : MajoranaIdx Γ}
    (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) :
    majoranaOp w * majoranaOp x * majoranaOp y * majoranaOp z =
      majoranaOp y * majoranaOp z * majoranaOp w * majoranaOp x := by
  have h1 := majoranaOp_mul_swap hwy; have h2 := majoranaOp_mul_swap hwz
  have h3 := majoranaOp_mul_swap hxy; have h4 := majoranaOp_mul_swap hxz
  calc majoranaOp w * majoranaOp x * majoranaOp y * majoranaOp z
      = -(majoranaOp w * majoranaOp y * (majoranaOp x * majoranaOp z)) := by
        rw [Matrix.mul_assoc (majoranaOp w), h3, Matrix.mul_neg, Matrix.neg_mul]
        simp only [Matrix.mul_assoc]
    _ = majoranaOp w * majoranaOp y * (majoranaOp z * majoranaOp x) := by
        rw [h4, Matrix.mul_neg, neg_neg]
    _ = -(majoranaOp y * (majoranaOp w * majoranaOp z) * majoranaOp x) := by
        rw [h1, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
    _ = majoranaOp y * majoranaOp z * majoranaOp w * majoranaOp x := by
        rw [h2, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]

/-- General Majorana expansion of `pairCorrOp i j` for arbitrary sites $i, j$. -/
theorem pairCorrOp_eq_majorana (i j : Γ) :
    pairCorrOp i j =
      -(1 / 16 : ℂ) • pairOpTerm1 i j - (Complex.I / 16) • pairOpTerm2Raw i j := by
  rw [pairCorrOp_def, Matrix.mul_assoc (createMat (.up, i) * createMat (.down, i)),
    createMat_pair_eq_majorana i, annihilMat_pair_eq_majorana j,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  set Xi := majoranaA (.up, i) * majoranaA (.down, i) - majoranaB (.up, i) * majoranaB (.down, i)
  set Yi := majoranaA (.up, i) * majoranaB (.down, i) - majoranaA (.down, i) * majoranaB (.up, i)
  set Xj := majoranaA (.up, j) * majoranaA (.down, j) - majoranaB (.up, j) * majoranaB (.down, j)
  set Yj := majoranaA (.up, j) * majoranaB (.down, j) - majoranaA (.down, j) * majoranaB (.up, j)
  have h1 : Xi * Xj + Yi * Yj = pairOpTerm1 i j := by
    dsimp only [Xi, Yi, Xj, Yj, pairOpTerm1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    have hbb_aa : majoranaB (Γ := Γ) (.up, i) * majoranaB (.down, i) *
        majoranaA (.up, j) * majoranaA (.down, j) =
        majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, i) * majoranaB (.down, i) := by
      simpa using majoranaOp_pair_comm_pair (w := (1, .up, i)) (x := (1, .down, i))
        (y := (0, .up, j)) (z := (0, .down, j)) (by simp) (by simp) (by simp) (by simp)
    rw [hbb_aa, swap_mid_ba, swap_mid_ba, swap_mid_ba, swap_mid_ba]; abel
  have h2 : Xi * Yj - Yi * Xj = pairOpTerm2Raw i j := by
    dsimp only [Xi, Yi, Xj, Yj, pairOpTerm2Raw]
    simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]; abel
  rw [← h1, ← h2, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, smul_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul]
  ext s t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Off-site ($i \ne j$) Majorana expansion of `pairCorrOp i j` with right-ordered $b$
operators. -/
theorem pairCorrOp_ne_eq_majorana {i j : Γ} (hij : i ≠ j) :
    pairCorrOp i j = -(1 / 16 : ℂ) • pairOpTerm1 i j - (Complex.I / 16) • pairOpTerm2 i j := by
  have ht : pairOpTerm2Raw (Γ := Γ) i j = pairOpTerm2 i j := by
    have h2 : majoranaB (Γ := Γ) (.up, i) * majoranaB (.down, i) *
        majoranaA (.down, j) * majoranaB (.up, j) =
        majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.up, i) * majoranaB (.down, i) := by
      simpa using majoranaOp_pair_comm_pair (w := (1, .up, i)) (x := (1, .down, i))
        (y := (0, .down, j)) (z := (1, .up, j))
        (by simp) (by simp [hij]) (by simp) (by simp [hij])
    have h3 : majoranaB (Γ := Γ) (.up, i) * majoranaB (.down, i) *
        majoranaA (.up, j) * majoranaB (.down, j) =
        majoranaA (.up, j) * majoranaB (.down, j) * majoranaB (.up, i) * majoranaB (.down, i) := by
      simpa using majoranaOp_pair_comm_pair (w := (1, .up, i)) (x := (1, .down, i))
        (y := (0, .up, j)) (z := (1, .down, j))
        (by simp) (by simp [hij]) (by simp) (by simp [hij])
    have h5 : majoranaA (Γ := Γ) (.up, i) * majoranaB (.down, i) *
        majoranaA (.up, j) * majoranaA (.down, j) =
        majoranaA (.up, j) * majoranaA (.down, j) * majoranaA (.up, i) * majoranaB (.down, i) := by
      simpa using majoranaOp_pair_comm_pair (w := (0, .up, i)) (x := (1, .down, i))
        (y := (0, .up, j)) (z := (0, .down, j))
        (by simp [hij]) (by simp [hij]) (by simp) (by simp)
    have h7 : majoranaA (Γ := Γ) (.down, i) * majoranaB (.up, i) *
        majoranaA (.up, j) * majoranaA (.down, j) =
        majoranaA (.up, j) * majoranaA (.down, j) * majoranaA (.down, i) * majoranaB (.up, i) := by
      simpa using majoranaOp_pair_comm_pair (w := (0, .down, i)) (x := (1, .up, i))
        (y := (0, .up, j)) (z := (0, .down, j))
        (by simp [hij]) (by simp [hij]) (by simp) (by simp)
    dsimp only [pairOpTerm2Raw, pairOpTerm2]; rw [h2, h3, h5, h7]
  rw [pairCorrOp_eq_majorana, ht]

theorem pairCorrOp_diag_eq_numberMat (j : Γ) :
    pairCorrOp (Γ := Γ) j j = numberMat (.up, j) * numberMat (.down, j) := by
  rw [pairCorrOp_def, numberMat_eq, numberMat_eq]
  have h1 : annihilMat (Γ := Γ) (.down, j) * annihilMat (.up, j) =
      -(annihilMat (.up, j) * annihilMat (.down, j)) :=
    eq_neg_of_add_eq_zero_left (annihilMat_anticomm (.down, j) (.up, j))
  have h2 : createMat (Γ := Γ) (.down, j) * annihilMat (.up, j) =
      -(annihilMat (.up, j) * createMat (.down, j)) := by
    have h := annihilMat_createMat_anticomm (Γ := Γ) (.up, j) (.down, j)
    simp only [Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  calc createMat (.up, j) * createMat (.down, j) * annihilMat (.down, j) * annihilMat (.up, j)
      = createMat (.up, j) * createMat (.down, j) *
          (annihilMat (.down, j) * annihilMat (.up, j)) := by simp only [Matrix.mul_assoc]
    _ = -(createMat (.up, j) * (createMat (.down, j) * annihilMat (.up, j)) *
          annihilMat (.down, j)) := by rw [h1, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
    _ = createMat (.up, j) * annihilMat (.up, j) *
          (createMat (.down, j) * annihilMat (.down, j)) := by
        rw [h2, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; simp only [Matrix.mul_assoc]

/-- On-site Majorana decomposition of `pairCorrOp j j`. -/
theorem pairCorrOp_diag_eq_majorana (j : Γ) :
    pairCorrOp (Γ := Γ) j j =
      (1 / 4 : ℂ) • (majoranaA (.up, j) * majoranaA (.down, j) *
          majoranaB (.up, j) * majoranaB (.down, j)) +
      (Complex.I / 4) • (majoranaA (.up, j) * majoranaB (.up, j) +
          majoranaA (.down, j) * majoranaB (.down, j)) + (1 / 4 : ℂ) • 1 := by
  rw [pairCorrOp_diag_eq_numberMat, numberMat_eq_majorana, numberMat_eq_majorana]
  have h4 : majoranaA (Γ := Γ) (.up, j) * majoranaB (.up, j) *
      (majoranaA (.down, j) * majoranaB (.down, j)) =
      -(majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j)) := by
    rw [majorana4_reorder j, neg_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h4, smul_neg]
  ext s t
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

private def fockExpect (hs : List (CMat Γ)) (A : FockMat Γ) : ℂ :=
  Matrix.trace (A * fockEvolution hs) / fockPartition hs

private lemma fockExpect_add (hs : List (CMat Γ)) (A B : FockMat Γ) :
    fockExpect hs (A + B) = fockExpect hs A + fockExpect hs B := by
  simp [fockExpect, Matrix.add_mul, Matrix.trace_add, add_div]

private lemma fockExpect_sub (hs : List (CMat Γ)) (A B : FockMat Γ) :
    fockExpect hs (A - B) = fockExpect hs A - fockExpect hs B := by
  simp [fockExpect, Matrix.sub_mul, Matrix.trace_sub, sub_div]

private lemma fockExpect_neg (hs : List (CMat Γ)) (A : FockMat Γ) :
    fockExpect hs (-A) = -fockExpect hs A := by
  simp [fockExpect, Matrix.trace_neg, neg_div]

private lemma fockExpect_smul (hs : List (CMat Γ)) (c : ℂ) (A : FockMat Γ) :
    fockExpect hs (c • A) = c * fockExpect hs A := by
  simp [fockExpect, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

private lemma fockExpect_one {hs : List (CMat Γ)} (hZ : fockPartition hs ≠ 0) :
    fockExpect hs 1 = 1 := by
  rw [fockExpect, Matrix.one_mul, ← fockPartition_eq, div_self hZ]

private lemma fockExpect_twoPt_offDiag (hs : List (CMat Γ)) {x y : MajoranaIdx Γ} (hxy : x ≠ y) :
    fockExpect hs (majoranaOp x * majoranaOp y) =
      (-Complex.I) * (Complex.I • majoranaCorrMat hs) x y := by
  rw [fockExpect, show Matrix.trace (majoranaOp x * majoranaOp y * fockEvolution hs) /
      fockPartition hs = majoranaTwoPt hs x y from rfl,
    ← majoranaCorrMat_offDiag hs hxy, Matrix.smul_apply, smul_eq_mul]
  linear_combination (majoranaCorrMat hs x y) * Complex.I_sq

private lemma fockExpect_abab_same {hs : List (CMat Γ)} (hZ : fockPartition hs ≠ 0)
    (p : SpinSite Γ) :
    fockExpect hs (majoranaA p * majoranaB p * (majoranaA p * majoranaB p)) = -1 := by
  have hsq : majoranaA p * majoranaB p * (majoranaA p * majoranaB p) = -(1 : FockMat Γ) := by
    calc majoranaA p * majoranaB p * (majoranaA p * majoranaB p)
        = majoranaA p * (majoranaB p * majoranaA p) * majoranaB p := by simp only [Matrix.mul_assoc]
      _ = -(majoranaA p * majoranaA p * (majoranaB p * majoranaB p)) := by
          rw [majoranaB_swap_majoranaA, Matrix.mul_neg, Matrix.neg_mul]
          simp only [Matrix.mul_assoc]
      _ = -1 := by
          rcases p with ⟨σ, j⟩
          rw [← majoranaOp_zero, ← majoranaOp_one, majoranaOp_sq, majoranaOp_sq, Matrix.one_mul]
  rw [hsq, fockExpect_neg, fockExpect_one hZ]

private lemma fockExpect_fourPt_distinct {hs : List (CMat Γ)} (hskew : ∀ h ∈ hs, hᵀ = -h)
    (hZ : fockPartition hs ≠ 0) (hdet : (1 + thermoEvolution hs).det ≠ 0)
    (w x y z : MajoranaIdx Γ) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    fockExpect hs (majoranaOp w * majoranaOp x * majoranaOp y * majoranaOp z) =
      wick4 (Complex.I • majoranaCorrMat hs) w x y z := by
  rw [fockExpect, majoranaFourPt_wick hskew hZ hdet w x y z, wick4_def,
    ← majoranaCorrMat_offDiag hs hwx, ← majoranaCorrMat_offDiag hs hyz,
    ← majoranaCorrMat_offDiag hs hwy, ← majoranaCorrMat_offDiag hs hxz,
    ← majoranaCorrMat_offDiag hs hwz, ← majoranaCorrMat_offDiag hs hxy]
  simp only [Matrix.smul_apply, smul_eq_mul]
  linear_combination
    (majoranaCorrMat hs w x * majoranaCorrMat hs y z -
      majoranaCorrMat hs w y * majoranaCorrMat hs x z +
      majoranaCorrMat hs w z * majoranaCorrMat hs x y) * Complex.I_sq

/-- Exact Wick contraction identity for `spinCorrOp` on `fockEvolution hs`. -/
theorem trace_spinCorrOp_fockEvolution_div
    {hs : List (CMat Γ)} (hskew : ∀ h ∈ hs, hᵀ = -h)
    (hZ : fockPartition hs ≠ 0) (hdet : (1 + thermoEvolution hs).det ≠ 0) (i j : Γ) :
    Matrix.trace (spinCorrOp i j * fockEvolution hs) / fockPartition hs =
      spinCorrWick (Complex.I • majoranaCorrMat hs) i j := by
  change fockExpect hs (spinCorrOp i j) = _
  rw [spinCorrOp_eq_majorana, fockExpect_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    fockExpect_sub, fockExpect_sub, fockExpect_sub]
  have hGskew : (Complex.I • majoranaCorrMat hs)ᵀ = -(Complex.I • majoranaCorrMat hs) := by
    rw [Matrix.transpose_smul, majoranaCorrMat_transpose hskew hZ hdet, smul_neg]
  have hsk : ∀ a b : MajoranaIdx Γ,
      (Complex.I • majoranaCorrMat hs) a b = -((Complex.I • majoranaCorrMat hs) b a) :=
    fun a b ↦ by simpa using congr_fun (congr_fun hGskew b) a
  have hab : ∀ (σ τ : Spin) (a b : Γ), (σ, a) ≠ (τ, b) →
      fockExpect hs (majoranaA (σ, a) * majoranaB (σ, a) *
          (majoranaA (τ, b) * majoranaB (τ, b))) =
        wick4 (Complex.I • majoranaCorrMat hs) (0, σ, a) (1, σ, a) (0, τ, b) (1, τ, b) :=
    fun σ τ a b hne ↦ by
      rw [← Matrix.mul_assoc]
      have h00 : ((0, σ, a) : MajoranaIdx Γ) ≠ (0, τ, b) := fun h ↦ hne (Prod.mk.inj h).2
      have h11 : ((1, σ, a) : MajoranaIdx Γ) ≠ (1, τ, b) := fun h ↦ hne (Prod.mk.inj h).2
      simpa using fockExpect_fourPt_distinct hskew hZ hdet (0, σ, a) (1, σ, a) (0, τ, b) (1, τ, b)
        (by simp) h00 (by simp) (by simp) h11 (by simp)
  by_cases hij : i = j
  · subst hij
    rw [spinCorrWick_diag, fockExpect_abab_same hZ (.up, i), fockExpect_abab_same hZ (.down, i),
      hab .up .down i i (by simp), hab .down .up i i (by simp), wick4_def, wick4_def,
      hsk (1, .up, i) (0, .down, i), hsk (0, .down, i) (0, .up, i),
      hsk (1, .down, i) (1, .up, i), hsk (1, .down, i) (0, .up, i)]
    ring
  · rw [spinCorrWick_ne _ hij,
      hab .up .up i j (by simp [hij]), hab .down .down i j (by simp [hij]),
      hab .up .down i j (by simp), hab .down .up i j (by simp),
      wick4_def, wick4_def, wick4_def, wick4_def,
      hsk (1, .up, i) (0, .up, j), hsk (1, .down, i) (0, .down, j),
      hsk (1, .up, i) (0, .down, j), hsk (1, .down, i) (0, .up, j)]
    ring

/-- Exact Wick contraction identity for `pairCorrOp` on `fockEvolution hs`. -/
theorem trace_pairCorrOp_fockEvolution_div
    {hs : List (CMat Γ)} (hskew : ∀ h ∈ hs, hᵀ = -h)
    (hZ : fockPartition hs ≠ 0) (hdet : (1 + thermoEvolution hs).det ≠ 0) (i j : Γ) :
    Matrix.trace (pairCorrOp i j * fockEvolution hs) / fockPartition hs =
      pairCorrWick (Complex.I • majoranaCorrMat hs) i j := by
  change fockExpect hs (pairCorrOp i j) = _
  have hw4 := fockExpect_fourPt_distinct hskew hZ hdet
  by_cases hij : i = j
  · subst hij
    rw [pairCorrOp_diag_eq_majorana, pairCorrWick_diag, fockExpect_add, fockExpect_add,
      fockExpect_smul, fockExpect_smul, fockExpect_add, fockExpect_smul, fockExpect_one hZ]
    have h1 := fockExpect_twoPt_offDiag hs (x := (0, .up, i)) (y := (1, .up, i)) (by simp)
    have h2 := fockExpect_twoPt_offDiag hs (x := (0, .down, i)) (y := (1, .down, i)) (by simp)
    have h4 := hw4 (0, .up, i) (0, .down, i) (1, .up, i) (1, .down, i)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    simp only [majoranaOp_zero, majoranaOp_one] at h1 h2 h4
    rw [h1, h2, h4, wick4_def]
    linear_combination -((Complex.I • majoranaCorrMat hs) (0, .up, i) (1, .up, i) +
      (Complex.I • majoranaCorrMat hs) (0, .down, i) (1, .down, i)) / 4 * Complex.I_sq
  · have hji : j ≠ i := Ne.symm hij
    rw [pairCorrOp_ne_eq_majorana hij, pairCorrWick_ne _ hij, fockExpect_sub, fockExpect_smul,
      fockExpect_smul]
    have ht1 : fockExpect hs (pairOpTerm1 i j) =
        pairWickTerm1 (Complex.I • majoranaCorrMat hs) i j := by
      have e1 := hw4 (0, .up, i) (0, .down, i) (0, .up, j) (0, .down, j)
        (by simp) (by simp [hij]) (by simp [hij]) (by simp [hij]) (by simp [hij]) (by simp)
      have e2 := hw4 (1, .up, i) (1, .down, i) (1, .up, j) (1, .down, j)
        (by simp) (by simp [hij]) (by simp [hij]) (by simp [hij]) (by simp [hij]) (by simp)
      have e3 := hw4 (0, .up, i) (0, .down, i) (1, .up, j) (1, .down, j)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have e4 := hw4 (0, .up, j) (0, .down, j) (1, .up, i) (1, .down, i)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have e5 := hw4 (0, .up, i) (0, .up, j) (1, .down, i) (1, .down, j)
        (by simp [hij]) (by simp) (by simp) (by simp) (by simp) (by simp [hij])
      have e6 := hw4 (0, .down, i) (0, .down, j) (1, .up, i) (1, .up, j)
        (by simp [hij]) (by simp) (by simp) (by simp) (by simp) (by simp [hij])
      have e7 := hw4 (0, .up, i) (0, .down, j) (1, .down, i) (1, .up, j)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have e8 := hw4 (0, .down, i) (0, .up, j) (1, .up, i) (1, .down, j)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      simp only [majoranaOp_zero, majoranaOp_one] at e1 e2 e3 e4 e5 e6 e7 e8
      dsimp only [pairOpTerm1, pairWickTerm1]
      simp only [fockExpect_add, fockExpect_sub]
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
    have ht2 : fockExpect hs (pairOpTerm2 i j) =
        pairWickTerm2 (Complex.I • majoranaCorrMat hs) i j := by
      have e1 := hw4 (0, .up, i) (0, .down, i) (0, .up, j) (1, .down, j)
        (by simp) (by simp [hij]) (by simp) (by simp [hij]) (by simp) (by simp)
      have e2 := hw4 (0, .down, j) (1, .up, j) (1, .up, i) (1, .down, i)
        (by simp) (by simp) (by simp) (by simp [hji]) (by simp) (by simp)
      have e3 := hw4 (0, .up, j) (1, .down, j) (1, .up, i) (1, .down, i)
        (by simp) (by simp) (by simp) (by simp) (by simp [hji]) (by simp)
      have e4 := hw4 (0, .up, i) (0, .down, i) (0, .down, j) (1, .up, j)
        (by simp) (by simp [hij]) (by simp) (by simp [hij]) (by simp) (by simp)
      have e5 := hw4 (0, .up, j) (0, .down, j) (0, .up, i) (1, .down, i)
        (by simp) (by simp [hji]) (by simp) (by simp [hji]) (by simp) (by simp)
      have e6 := hw4 (0, .down, i) (1, .up, i) (1, .up, j) (1, .down, j)
        (by simp) (by simp) (by simp) (by simp [hij]) (by simp) (by simp)
      have e7 := hw4 (0, .up, j) (0, .down, j) (0, .down, i) (1, .up, i)
        (by simp) (by simp [hji]) (by simp) (by simp [hji]) (by simp) (by simp)
      have e8 := hw4 (0, .up, i) (1, .down, i) (1, .up, j) (1, .down, j)
        (by simp) (by simp) (by simp) (by simp) (by simp [hij]) (by simp)
      simp only [majoranaOp_zero, majoranaOp_one] at e1 e2 e3 e4 e5 e6 e7 e8
      dsimp only [pairOpTerm2, pairWickTerm2]
      simp only [fockExpect_add, fockExpect_sub]
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
    rw [ht1, ht2]

private lemma qmc_wick_tendsto (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (A : FockMat Γ) (W : CMat Γ → ℂ)
    (hW : ∀ (hs : List (CMat Γ)), (∀ h ∈ hs, hᵀ = -h) → fockPartition hs ≠ 0 →
      (1 + thermoEvolution hs).det ≠ 0 →
      Matrix.trace (A * fockEvolution hs) / fockPartition hs = W (Complex.I • majoranaCorrMat hs)) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, W (Complex.I • hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
            hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (grandCanonicalExpect β (hubbardH ε μ r s u) A)) := by
  obtain ⟨hev, hlim⟩ := tendsto_trace_hubbardTrotterOp_div ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    hw h1 h2 h3 A
  refine hlim.congr' ?_
  filter_upwards [hev] with k _
  have hae : (fun ω ↦
        W (Complex.I • hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
          hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω)
        =ᵐ[hubbardQMCMeasure Γ k]
      fun ω ↦ Matrix.trace (A *
        hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) := by
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε μ r s sqrtU ν₁ ν₂ ν₃
      ε₁ ε₂ ε₃ (β / k) k] with ω hdet
    set hs := hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
    have hskew := hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
    have hZ : fockPartition hs ≠ 0 := (fockPartition_ne_zero_iff_det_ne_zero hskew).mpr hdet
    have hG : hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω =
        majoranaCorrMat hs := ((theorem_5_1_corrMat hskew hZ hdet).1).symm
    change W (Complex.I • hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
      fockPartition hs = Matrix.trace (A * fockEvolution hs)
    rw [hG, ← hW hs hskew hZ hdet, div_mul_cancel₀ _ hZ]
  rw [integral_congr_ae hae,
    trace_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
      hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃ A,
    theorem_5_2_partition_discrete ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
      hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃]

/-- Exact Pfaffian QMC Lie–Trotter limit (`k → ∞`) for `spinCorrBeta`. -/
theorem spinCorrBeta_qmc_tendsto (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) (i j : Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, spinCorrWick (Complex.I •
              hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) i j *
            hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (spinCorrBeta ε μ r s u β i j)) :=
  qmc_wick_tendsto ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ hβ hw h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
    (spinCorrOp i j) (fun G ↦ spinCorrWick G i j)
    (fun _ hskew hZ hdet ↦ trace_spinCorrOp_fockEvolution_div hskew hZ hdet i j)

/-- Exact Pfaffian QMC Lie–Trotter limit (`k → ∞`) for `pairCorrBeta`. -/
theorem pairCorrBeta_qmc_tendsto (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) (i j : Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, pairCorrWick (Complex.I •
              hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) i j *
            hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
            ∂(hubbardQMCMeasure Γ k)) /
          (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
            ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (pairCorrBeta ε μ r s u β i j)) :=
  qmc_wick_tendsto ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ hβ hw h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
    (pairCorrOp i j) (fun G ↦ pairCorrWick G i j)
    (fun _ hskew hZ hdet ↦ trace_pairCorrOp_fockEvolution_div hskew hZ hdet i j)

end CorrelationOperatorsAndWick

end Papers.arxiv_2511_13581
