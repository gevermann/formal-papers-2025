module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2510_25948.AlternantMVOP
public import Papers.arxiv_2510_25948.BlockPowerMVOP
public import Papers.arxiv_2510_25948.MeixnerScalar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Vandermonde

/-!
# $n \times n$ Meixner Matrix-Valued Orthogonal Polynomials

Formalization of Section 6.1 (*A $n\times n$ Meixner type*, `MVOP_algebrav4.tex`,
`lines 1051–1130`) of Labriet–Morey–Vinet (`arXiv:2510.25948v2`): block-$n$ $\mathfrak{su}(1,1)$
actions (`meixnerP_pow_action`, `meixnerH_pow_eigen`, `meixnerP_pow_weak_recurrence`,
`meixnerH_pow_weak_tridiag`), alternant invertibility (`det_meixnerAlternantL`,
`isUnit_meixnerAlternantL`), orthogonality and difference equation (`meixnerPoly_orthogonality`,
`meixnerAlternantR_orthogonality`, `meixnerPoly_diff_eq`), un-inverted difference-equation
counterexample (`meixner_diff_eq_uninverted_counterexample`), and explicit $2 \times 2$ formulas
(`L(j)`, `L(j)⁻¹`, `W(j)`, `A_k`, `B_k`, `R_k(j)`, `Π_k(θ_j)`).

- **Source correspondence**: `lines 1051–1085`, `\label{eq:alternant-meixner}` (`line 1065`),
  `\label{eq:orth-meixner-nxn}` (`line 1079`), and explicit $2 \times 2$ formulas
  (`lines 1086–1125`).
- **Statement notes**: (1) `lines 1083–1085` omit `(e_0, Φ_j)⁻¹` on the right
  (`meixnerPoly_diff_eq`, refuted un-inverted by `meixner_diff_eq_uninverted_counterexample`);
  (2) `(β, c)` is swapped to `(c, β)` (`lines 1061, 1066, 1090, 1096–1097`) and `(c, ν)`
  (`lines 1121–1122`); `line 1082` cites Krawtchouk; `lines 1111, 1113` print `\rho_m^{-2}` for
  `(\rho^-_m)^2`.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module Nat

private lemma scalarMeixnerPoly_zero_left (s : ℕ) (β c : ℝ) : scalarMeixnerPoly 0 s β c = 1 := by
  rw [scalarMeixnerPoly_symm, scalarMeixnerPoly_eq_sum]; simp
private lemma scalarMeixnerPoly_one_left (s : ℕ) (β c : ℝ) :
    scalarMeixnerPoly 1 s β c = 1 + ((1 - 1 / c) / β) * (s : ℝ) := by
  rw [scalarMeixnerPoly_symm, scalarMeixnerPoly_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [ascPochhammer_one]; ring
private lemma inner_finiteSupport_ket (k : ℕ) (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪(finiteSupportBasis k : lp (fun _ : ℕ ↦ ℂ) 2), v⟫_ℂ = v k := by
  rw [finiteSupportBasis_apply]; exact (lp.inner_single_left _ _ _).trans (by simp)
private lemma meixnerH_pow_basis (β : ℝ) (m s : ℕ) : (meixnerH β ^ m) (finiteSupportBasis s) =
    ((meixnerLambda β s ^ m : ℝ) : ℂ) • finiteSupportBasis s := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, meixnerH_basis, LinearMap.map_smul, ih, smul_smul,
      pow_succ', Complex.ofReal_mul]

/-! ### 1. Block-$n$ $\mathfrak{su}(1,1)$ Action on Basis Frames (`lines 1054–1057`) -/

section MeixnerBlockAction

/-- Standard block-$n$ $M_n(\mathbb{C})$-basis `e_k = (|nk⟩, …, |nk+n-1⟩)`. -/
noncomputable def meixnerE (n : ℕ) [NeZero n] :
    Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → TauCeti.finiteSupportL2 ℂ) :=
  complexNatBasisToModuleBasis finiteSupportBasis

/-- Matrix-module operator `G(P^n)` acting on `Fin n → TauCeti.finiteSupportL2 ℂ`. -/
noncomputable def meixnerPn (n : ℕ) (β a : ℝ) :
    (Fin n → TauCeti.finiteSupportL2 ℂ) →ₗ[Matrix (Fin n) (Fin n) ℂ]
      (Fin n → TauCeti.finiteSupportL2 ℂ) :=
  (meixnerP β a ^ n).mapMatrixModule (Fin n)

/-- Off-diagonal block recurrence matrices `A_k = (P^n e_k, e_{k-1})` for `k ≥ 1`. -/
noncomputable def meixnerA (n : ℕ) [NeZero n] (β a : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if 0 < k then matInner (n := n) (meixnerPn n β a (meixnerE n k)) (meixnerE n (k - 1)) else 0

/-- Diagonal block recurrence matrices `B_k = (P^n e_k, e_k)`. -/
noncomputable def meixnerB (n : ℕ) [NeZero n] (β a : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  matInner (n := n) (meixnerPn n β a (meixnerE n k)) (meixnerE n k)

/-- Block diagonal eigenvalues `Λ_k = diag(λ_{nk}^n, …, λ_{nk+n-1}^n)` of `H^n` and `P^n`. -/
noncomputable def meixnerBlockEig (n : ℕ) (β : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦ ((meixnerLambda β (n * k + i.1) ^ n : ℝ) : ℂ)

/-- Standard computational block frame `e_k = (|nk⟩, …, |nk+n-1⟩)` in `Fin n → ℓ²(ℕ)`. -/
noncomputable def meixnerKetMod (n k : ℕ) (i : Fin n) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  meixnerKetHilbertBasis (n * k + i.1)

/-- Orthonormal spectral block frame `Φ_j = (|φ_{nj}⟩, …, |φ_{nj+n-1}⟩)` in `Fin n → ℓ²(ℕ)`. -/
noncomputable def meixnerPhiMod (n : ℕ) (β a : ℝ) (hβ : 0 < β) (ha : 0 < a)
    (j : ℕ) (i : Fin n) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  meixnerPhiHilbertBasis β a hβ ha (n * j + i.1)

private lemma meixnerKetMod_eq_basis (n : ℕ) [NeZero n] (k : ℕ) (i : Fin n) :
    meixnerKetMod n k i = (meixnerE n k i : lp (fun _ : ℕ ↦ ℂ) 2) := by
  simp [meixnerKetMod, meixnerE, complexNatBasisToModuleBasis_apply, finiteSupportBasis_apply,
    meixnerKetHilbertBasis_apply]

/-- Self-adjointness, countable tridiagonality, Hermitian `B_k`, and upper-triangular
invertibility of `A_k` (`k ≥ 1`) for `meixnerPn n β a` (`lines 1058, 1072`). -/
theorem meixnerP_pow_action (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : a ≠ 0) :
    IsMatSelfAdjoint (n := n) (meixnerPn n β a) ∧
    IsMatTridiagonalNat (meixnerPn n β a) (meixnerE n) (meixnerA n β a) (meixnerB n β a) ∧
    (∀ k : ℕ, meixnerB n β a k = (meixnerB n β a k)ᴴ) ∧
    (∀ k : ℕ, 1 ≤ k → (∀ r c : Fin n, c.1 < r.1 → meixnerA n β a k r c = 0) ∧
      (∀ r : Fin n, meixnerA n β a k r r = ∏ i ∈ Finset.range n,
        ((-(Real.sinh a / 2 * meixnerRhoMinus β (n * k + r.1 - i)) : ℝ) : ℂ)) ∧
      IsUnit (meixnerA n β a k)) := by
  have hket : Orthonormal ℂ finiteSupportBasis := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [finiteSupportBasis_apply] using orthonormal_iff_ite.mp finiteSupportVec_orthonormal i j
  let aCoeff : ℕ → ℂ := fun s ↦ ((-(Real.sinh a / 2 * meixnerRhoMinus β s) : ℝ) : ℂ)
  have ha_pos : ∀ k : ℕ, 1 ≤ k → aCoeff k ≠ 0 := fun k hk ↦ Complex.ofReal_ne_zero.mpr <|
    neg_ne_zero.mpr <| mul_ne_zero (div_ne_zero (Real.sinh_ne_zero.mpr ha) two_ne_zero)
      (Real.sqrt_pos.mpr (by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; nlinarith)).ne'
  have hP : ∀ s : ℕ, meixnerP β a (finiteSupportBasis s) =
      star (aCoeff (s + 1)) • finiteSupportBasis (s + 1) +
        ((Real.cosh a * meixnerLambda β s : ℝ) : ℂ) • finiteSupportBasis s +
        (if 0 < s then aCoeff s • finiteSupportBasis (s - 1) else 0) := fun s ↦ by
    rw [meixnerP_basis, meixnerRhoPlus_eq_rhoMinus_succ]
    simp only [aCoeff, Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    split_ifs <;> module
  exact action_pow_on_block_bases_nat (n := n) finiteSupportBasis hket (meixnerP β a)
    (meixnerP_isSymmetric β a) aCoeff (fun s ↦ Real.cosh a * meixnerLambda β s) ha_pos hP

/-- Diagonal eigenvalue action of `G(H^n)` on `meixnerE n k` (`line 1058`). -/
theorem meixnerH_pow_eigen (n : ℕ) [NeZero n] (β : ℝ) (k : ℕ) :
    ((meixnerH β ^ n).mapMatrixModule (Fin n)) (meixnerE n k) =
      meixnerBlockEig n β k • meixnerE n k := by
  ext i; simp only [LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
    Function.comp_apply, meixnerE, complexNatBasisToModuleBasis_apply, meixnerH_pow_basis,
    Matrix.Module.smul_apply, meixnerBlockEig, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Countable three-term recurrence for `(e_k, Φ_j)` induced by `P^n` (`lines 1072–1077`). -/
theorem meixnerP_pow_weak_recurrence (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (j k : ℕ) :
    (meixnerA n β a (k + 1))ᴴ *
        matInner (n := n) (meixnerKetMod n (k + 1)) (meixnerPhiMod n β a hβ ha j) +
      meixnerB n β a k * matInner (n := n) (meixnerKetMod n k) (meixnerPhiMod n β a hβ ha j) +
      (if 0 < k then meixnerA n β a k *
        matInner (n := n) (meixnerKetMod n (k - 1)) (meixnerPhiMod n β a hβ ha j) else 0) =
      matInner (n := n) (meixnerKetMod n k) (meixnerPhiMod n β a hβ ha j) *
        (meixnerBlockEig n β j)ᴴ := by
  have hφ : ∀ s r : ℕ, ⟪meixnerPhiVec β a hβ ha r,
        (TauCeti.finiteSupportL2 ℂ).subtype (meixnerP β a (finiteSupportBasis s))⟫_ℂ =
      star ((meixnerLambda β r : ℝ) : ℂ) *
        ⟪meixnerPhiVec β a hβ ha r,
          (TauCeti.finiteSupportL2 ℂ).subtype (finiteSupportBasis s)⟫_ℂ :=
    fun s r ↦ by
      rw [← inner_conj_symm (meixnerPhiVec β a hβ ha r), finiteSupportBasis_apply]
      change star ⟪(meixnerP β a (finiteSupportVec s) : lp _ 2), meixnerPhiVec β a hβ ha r⟫_ℂ = _
      rw [meixnerP_eigenvalue_inner β a hβ ha s r, star_mul']
      simp only [Complex.star_def, Complex.conj_ofReal, meixnerLambda_def,
        ← inner_conj_symm (meixnerPhiVec β a hβ ha r)]; rfl
  have hα : (Matrix.diagonal fun i : Fin n ↦ ((meixnerLambda β (n * j + i.1) : ℝ) : ℂ) ^ n) =
      meixnerBlockEig n β j := by ext r c; by_cases hrc : r = c <;> simp [meixnerBlockEig, hrc]
  simpa only [show ∀ m, (fun i : Fin n ↦ (TauCeti.finiteSupportL2 ℂ).subtype
      (complexNatBasisToModuleBasis (n := n) finiteSupportBasis m i)) = meixnerKetMod n m from
      fun m ↦ funext fun i ↦ (meixnerKetMod_eq_basis n m i).symm,
    show (fun i : Fin n ↦ meixnerPhiVec β a hβ ha (n * j + i.1)) =
      meixnerPhiMod n β a hβ ha j from
      funext fun i ↦ (meixnerPhiHilbertBasis_apply β a hβ ha (n * j + i.1)).symm, hα] using
    matInner_pow_nat_recurrence (n := n) (TauCeti.finiteSupportL2 ℂ).subtype finiteSupportBasis
      (meixnerP β a) (meixnerA n β a) (meixnerB n β a) (meixnerP_pow_action n hβ ha.ne').2.1
      (meixnerPhiVec β a hβ ha) (fun r ↦ (meixnerLambda β r : ℂ)) hφ j k

/-- Dual tridiagonal identity for `(e_k, Φ_j)` induced by `H^n` (`lines 1058, 1083–1085`). -/
theorem meixnerH_pow_weak_tridiag (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (k j : ℕ) :
    let M : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun r ↦ matInner (n := n) (meixnerKetMod n k) (meixnerPhiMod n β a hβ ha r)
    meixnerBlockEig n β k * M j =
      M (j + 1) * meixnerA n β a (j + 1) + M j * meixnerB n β a j +
        (if 0 < j then M (j - 1) * (meixnerA n β a j)ᴴ else 0) := by
  intro M; let S := finiteSupportBasis.constr ℂ (meixnerPhiVec β a hβ ha)
  have hS : ∀ r, S (finiteSupportBasis r) = meixnerPhiVec β a hβ ha r :=
    finiteSupportBasis.constr_basis ℂ (meixnerPhiVec β a hβ ha)
  have hstep : ∀ u v : TauCeti.finiteSupportL2 ℂ,
      ⟪(meixnerH β u : lp _ 2), S v⟫_ℂ = ⟪(u : lp _ 2), S (meixnerP β a v)⟫_ℂ := fun u v ↦ by
    rw [← finiteSupportBasis.linearCombination_repr u,
      ← finiteSupportBasis.linearCombination_repr v, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    simp_rw [map_sum, LinearMap.map_smul, Submodule.coe_sum, Submodule.coe_smul, inner_sum,
      sum_inner, inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    rw [hS, finiteSupportBasis_apply, meixnerH_tridiag_meixnerPhiVec_inner β a hβ ha r s,
      ← finiteSupportBasis_apply r, meixnerP_basis]
    simp only [map_sub, map_add, map_smul, hS]
    split_ifs <;> [simp only [map_smul, hS]; simp only [map_zero, sub_zero]]
  have hpow : ∀ m u v,
      ⟪((meixnerH β ^ m) u : lp _ 2), S v⟫_ℂ = ⟪(u : lp _ 2), S ((meixnerP β a ^ m) v)⟫_ℂ := by
    intro m; induction m with | zero => intro u v; simp | succ m ih =>
      intro u v; rw [pow_succ', mul_apply_eq_comp, hstep, ih, ← mul_apply_eq_comp, ← pow_succ]
  have he : ∀ m i, meixnerE n m i = finiteSupportBasis (n * m + i.1) :=
    complexNatBasisToModuleBasis_apply finiteSupportBasis
  have hC : ∀ (C : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (r c : Fin n),
      ⟪S ((C • meixnerE n m) c), (meixnerE n k r : lp _ 2)⟫_ℂ = (M m * Cᴴ) r c := fun C m r c ↦ by
    rw [Matrix.Module.smul_apply, map_sum, sum_inner, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [LinearMap.map_smul, inner_smul_left (𝕜 := ℂ), ← meixnerKetMod_eq_basis, he, hS,
      ← meixnerPhiHilbertBasis_apply β a hβ ha]
    dsimp only [M]; rw [matInner_fun_apply, conjTranspose_apply, RCLike.star_def, mul_comm]; rfl
  ext r c
  have hconj := congrArg star (hpow n (meixnerE n k r) (meixnerE n j c))
  simp only [RCLike.star_def, inner_conj_symm] at hconj
  have hL : ⟪S (meixnerE n j c), ((meixnerH β ^ n) (meixnerE n k r) : lp _ 2)⟫_ℂ =
      (meixnerBlockEig n β k * M j) r c := by
    rw [he, he, meixnerH_pow_basis, Submodule.coe_smul, inner_smul_right (𝕜 := ℂ), hS,
      ← meixnerPhiHilbertBasis_apply β a hβ ha, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · dsimp only [M]; rw [matInner_fun_apply, meixnerBlockEig, Matrix.diagonal_apply_eq,
        meixnerPhiMod, meixnerKetMod_eq_basis, he]
    · intro s _ hsr; rw [meixnerBlockEig, Matrix.diagonal_apply_ne _ hsr.symm, zero_mul]
  have hR : ⟪S ((meixnerP β a ^ n) (meixnerE n j c)), (meixnerE n k r : lp _ 2)⟫_ℂ =
      (M (j + 1) * meixnerA n β a (j + 1) + M j * meixnerB n β a j +
        (if 0 < j then M (j - 1) * (meixnerA n β a j)ᴴ else 0)) r c := by
    change ⟪S (meixnerPn n β a (meixnerE n j) c), _⟫_ℂ = _
    rw [(meixnerP_pow_action n hβ ha.ne').2.1 j, Pi.add_apply, Pi.add_apply, map_add, map_add,
      inner_add_left, inner_add_left, hC _ (j + 1) r c, conjTranspose_conjTranspose,
      hC _ j r c, ← (meixnerP_pow_action n hβ ha.ne').2.2.1 j]
    split_ifs <;> [rw [hC _ (j - 1) r c, Matrix.add_apply, Matrix.add_apply]; simp]
  exact hL.symm.trans (hconj.trans hR)

end MeixnerBlockAction

/-! ### 2. Alternant Invertibility, MVOP Orthogonality, and Difference Equation
(`lines 1059–1085`) -/

section MeixnerAlternantAndMVOP

/-- Normalized scalar Meixner kernel `S_{r,s} = M_r(s; β, c) h_r^{-1/2}`. -/
noncomputable def meixnerAlternantS (β c : ℝ) (r s : ℕ) : ℂ :=
  ((scalarMeixnerPoly r s β c * (meixnerNorm β c r) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- Meixner alternant matrix `L(j)_{i,ℓ} = M_i(nj + ℓ; β, c) h_i^{-1/2}`
(`\label{eq:alternant-meixner}`, `line 1065`). -/
noncomputable def meixnerAlternantL (n : ℕ) (β c : ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  alternantL n (meixnerAlternantS β c) j

/-- Meixner block polynomial matrix `R_k(j)_{i,ℓ} = M_{nk+i}(nj + ℓ; β, c) h_{nk+i}^{-1/2}`
(`line 1118`). -/
noncomputable def meixnerAlternantR (n : ℕ) (β c : ℝ) (k j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  alternantR n (meixnerAlternantS β c) k j

/-- Matrix-valued Meixner orthogonal polynomials `Π_k` (`lines 1072–1077`). -/
noncomputable def meixnerPoly (n : ℕ) [NeZero n] (β a : ℝ) (k : ℕ) :
    Polynomial (Matrix (Fin n) (Fin n) ℂ) := mvopPoly (meixnerA n β a) (meixnerB n β a) k

/-- Matrix spectral point `θ_j = (e_0, Φ_j) α_j^* (e_0, Φ_j)⁻¹` (`lines 1072–1077`). -/
noncomputable def meixnerTheta (n : ℕ) (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  spectralTheta (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha j)
    (meixnerBlockEig n β j)

/-- Matrix orthogonality weight `W(j) = (e_0, Φ_j)(e_0, Φ_j)^ᴴ` (`lines 1079–1080`). -/
noncomputable def meixnerWeightMat (n : ℕ) (β a : ℝ) (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  mvopWeight (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha j)

private noncomputable def meixnerRowPoly (β c : ℝ) (i : ℕ) : Polynomial ℂ :=
  Polynomial.C ((meixnerNorm β c i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ m ∈ Finset.range (i + 1),
    Polynomial.C ((((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (-(i : ℝ)) *
      ((ascPochhammer ℝ m).eval β)⁻¹ * (1 - 1 / c) ^ m : ℝ) : ℂ)) *
      ((ascPochhammer ℂ m).comp (-Polynomial.X))

private lemma meixnerRowPoly_eval (β c : ℝ) (i s : ℕ) :
    (meixnerRowPoly β c i).eval (s : ℂ) = meixnerAlternantS β c i s := by
  have hev : ∀ m : ℕ, ((ascPochhammer ℂ m).comp (-Polynomial.X)).eval (s : ℂ) =
      (((ascPochhammer ℝ m).eval (-(s : ℝ)) : ℝ) : ℂ) := fun m ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      ← ascPochhammer_map Complex.ofRealHom m, Polynomial.eval_map, ← Complex.ofReal_natCast,
      ← Complex.ofReal_neg]; exact Polynomial.eval₂_hom _ _
  rw [meixnerRowPoly, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
    map_sum, meixnerAlternantS, scalarMeixnerPoly_symm, scalarMeixnerPoly_eq_sum]
  push_cast; rw [mul_comm]; refine congrArg (· * _) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hev]; ring

private lemma meixnerPochNeg_natDegree (m : ℕ) :
    ((ascPochhammer ℂ m).comp (-Polynomial.X)).natDegree = m := by
  rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_neg,
    Polynomial.natDegree_X, mul_one]

private lemma meixnerRowPoly_natDegree_le (β c : ℝ) (i : ℕ) :
    (meixnerRowPoly β c i).natDegree ≤ i :=
  (Polynomial.natDegree_C_mul_le _ _).trans <| Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm ↦ (Polynomial.natDegree_C_mul_le _ _).trans <|
      (meixnerPochNeg_natDegree m).le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

private lemma meixnerRowPoly_coeff_self (β c : ℝ) (i : ℕ) :
    (meixnerRowPoly β c i).coeff i = ((((ascPochhammer ℝ i).eval β)⁻¹ * (1 - 1 / c) ^ i *
      meixnerNorm β c i ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [meixnerRowPoly, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (lt_add_one i))]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hcoeff : ((ascPochhammer ℂ i).comp (-Polynomial.X)).coeff i = (-1 : ℂ) ^ i := by
      conv_lhs => arg 2; rw [← meixnerPochNeg_natDegree i]
      rw [Polynomial.coeff_natDegree, Polynomial.comp_neg_X_leadingCoeff_eq,
        ascPochhammer_natDegree, (monic_ascPochhammer ℂ i).leadingCoeff, mul_one]
    have hneg : (i ! : ℝ)⁻¹ * (ascPochhammer ℝ i).eval (-(i : ℝ)) * (-1 : ℝ) ^ i = 1 := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_self]; field_simp [Nat.cast_ne_zero.mpr i.factorial_ne_zero]
      rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num
    rw [hcoeff, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by linear_combination (((ascPochhammer ℝ i).eval β)⁻¹ *
      (1 - 1 / c) ^ i * meixnerNorm β c i ^ (-(1 / 2 : ℝ))) * hneg)
  · intro m hm hmi; rw [Polynomial.lcoeff_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
      ((meixnerPochNeg_natDegree m).trans_lt
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmi)))

/-- Exact determinant of `meixnerAlternantL n β c j` via Vandermonde polynomial factorization. -/
theorem det_meixnerAlternantL (n : ℕ) (β c : ℝ) (j : ℕ) :
    (meixnerAlternantL n β c j).det =
      (∏ i : Fin n, ∏ ℓ ∈ Finset.Ioi i, ((ℓ.1 : ℂ) - (i.1 : ℂ))) *
        ∏ i : Fin n, ((((ascPochhammer ℝ i.1).eval β)⁻¹ * (1 - 1 / c) ^ i.1 *
          (meixnerNorm β c i.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let v : Fin n → ℂ := fun ℓ ↦ ((n * j + ℓ.1 : ℕ) : ℂ)
  let p : Fin n → Polynomial ℂ := fun i ↦ meixnerRowPoly β c i.1
  have hT : (meixnerAlternantL n β c j)ᵀ = Matrix.of fun ℓ i ↦ (p i).eval (v ℓ) := by
    ext ℓ i; rw [Matrix.transpose_apply, Matrix.of_apply, meixnerRowPoly_eval]; rfl
  rw [← Matrix.det_transpose, hT,
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p
      (fun i ↦ meixnerRowPoly_natDegree_le β c i.1), Matrix.det_mul]
  congr 1
  · rw [show v = fun ℓ : Fin n ↦ (ℓ.1 : ℂ) + ((n * j : ℕ) : ℂ) from by ext ℓ; push_cast [v]; ring,
      Matrix.det_vandermonde_add, Matrix.det_vandermonde]
  · rw [Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular p
      (fun i ↦ meixnerRowPoly_natDegree_le β c i.1))]
    exact Finset.prod_congr rfl fun i _ ↦ meixnerRowPoly_coeff_self β c i.1

/-- Invertibility of `meixnerAlternantL n β c j` for all `n : ℕ`, `0 < β`, `0 < c < 1`. -/
theorem isUnit_meixnerAlternantL (n : ℕ) {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1)
    (j : ℕ) : IsUnit (meixnerAlternantL n β c j) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_meixnerAlternantL]
  refine isUnit_iff_ne_zero.mpr (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne
      (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hℓ))).ne'))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr ?_))
  have h1c : 1 - 1 / c ≠ 0 := by have : 1 < 1 / c := (one_lt_div hc0).mpr hc1; linarith
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (ascPochhammer_pos i.1 β hβ).ne')
    (pow_ne_zero i.1 h1c)) (Real.rpow_pos_of_pos (meixnerNorm_pos hβ hc0 hc1 i.1) _).ne'

private lemma inner_meixnerPhiMod_ketMod (n : ℕ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (k j : ℕ) (i ℓ : Fin n) :
    ⟪meixnerPhiMod n β a hβ ha j ℓ, meixnerKetMod n k i⟫_ℂ =
      meixnerAlternantS β (meixnerC a) (n * k + i.1) (n * j + ℓ.1) *
        (Real.sqrt (meixnerWeight β (meixnerC a) (n * j + ℓ.1)) : ℂ) := by
  rw [meixnerPhiMod, meixnerPhiHilbertBasis_apply, meixnerKetMod, meixnerKetHilbertBasis_apply,
    ← inner_conj_symm (meixnerPhiVec β a hβ ha _), ← finiteSupportBasis_apply,
    inner_finiteSupport_ket, meixnerPhiVec_apply, Complex.conj_ofReal, Real.sqrt_eq_rpow,
    meixnerAlternantS, ← Complex.ofReal_mul]

/-- Alternant factorization `(e_0, Φ_j) = L(j) diag(w_{nj}^{1/2}, …, w_{nj+n-1}^{1/2})`
(`line 1069`). -/
theorem matInner_meixnerKetMod_phiMod_zero (n : ℕ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    matInner (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha j) =
      meixnerAlternantL n β (meixnerC a) j * Matrix.diagonal fun ℓ : Fin n ↦
        (Real.sqrt (meixnerWeight β (meixnerC a) (n * j + ℓ.1)) : ℂ) :=
  (alternant_factorization_nat (meixnerKetMod n) (meixnerPhiMod n β a hβ ha)
    (meixnerAlternantS β (meixnerC a)) (meixnerWeight β (meixnerC a))
    (fun s ↦ (meixnerWeight_pos hβ (meixnerC_pos ha) s).le)
    (inner_meixnerPhiMod_ketMod n hβ ha)).1 j

/-- Invertibility of `(e_0, Φ_j)` (`line 1063`). -/
theorem isUnit_matInner_meixnerKetMod_zero_phiMod (n : ℕ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (j : ℕ) : IsUnit (matInner (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha j)) := by
  rw [matInner_meixnerKetMod_phiMod_zero]
  refine (isUnit_meixnerAlternantL n hβ (meixnerC_pos ha) (meixnerC_lt_one a) j).mul ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (meixnerWeight_pos hβ (meixnerC_pos ha) _)).ne')

/-- Weight factorization `W(j) = L(j) D(j) L(j)^ᴴ` (`\eqref{eq:orth-meixner-nxn}`,
`lines 1079–1080`). -/
theorem meixnerWeightMat_eq_alternant (n : ℕ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    meixnerWeightMat n β a hβ ha j =
      meixnerAlternantL n β (meixnerC a) j * diagW n (meixnerWeight β (meixnerC a)) j *
        (meixnerAlternantL n β (meixnerC a) j)ᴴ :=
  (alternant_factorization_nat (meixnerKetMod n) (meixnerPhiMod n β a hβ ha)
    (meixnerAlternantS β (meixnerC a)) (meixnerWeight β (meixnerC a))
    (fun s ↦ (meixnerWeight_pos hβ (meixnerC_pos ha) s).le)
    (inner_meixnerPhiMod_ketMod n hβ ha)).2.1 j

/-- Spectral matrix simplification `θ_j = L(j) α_j L(j)⁻¹` (`lines 1072–1077`). -/
theorem meixnerTheta_eq_alternantL_conj (n : ℕ) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    meixnerTheta n β a hβ ha j = meixnerAlternantL n β (meixnerC a) j * meixnerBlockEig n β j *
      (meixnerAlternantL n β (meixnerC a) j)⁻¹ := by
  let L := meixnerAlternantL n β (meixnerC a) j
  let Dsq : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun ℓ : Fin n ↦
    (Real.sqrt (meixnerWeight β (meixnerC a) (n * j + ℓ.1)) : ℂ)
  have hDsq : IsUnit Dsq := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (meixnerWeight_pos hβ (meixnerC_pos ha) _)).ne'
  change matInner (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha j) *
    (meixnerBlockEig n β j)ᴴ * Ring.inverse (matInner (n := n) _ _) = _
  rw [matInner_meixnerKetMod_phiMod_zero, show (meixnerBlockEig n β j)ᴴ = meixnerBlockEig n β j by
      ext r c; by_cases hrc : r = c <;> simp [meixnerBlockEig, hrc, Ne.symm],
    Ring.inverse_mul (Or.inl (isUnit_meixnerAlternantL n hβ (meixnerC_pos ha)
      (meixnerC_lt_one a) j)), Matrix.nonsing_inv_eq_ringInverse]
  have hcomm : Dsq * meixnerBlockEig n β j = meixnerBlockEig n β j * Dsq := by
    ext r c; by_cases hrc : r = c <;> simp [Dsq, meixnerBlockEig, hrc, mul_comm]
  change L * Dsq * meixnerBlockEig n β j * (Ring.inverse Dsq * Ring.inverse L) = _
  rw [show L * Dsq * meixnerBlockEig n β j * (Ring.inverse Dsq * Ring.inverse L) =
      L * (Dsq * meixnerBlockEig n β j) * Ring.inverse Dsq * Ring.inverse L by noncomm_ring,
    hcomm, show L * (meixnerBlockEig n β j * Dsq) * Ring.inverse Dsq * Ring.inverse L =
      L * meixnerBlockEig n β j * (Dsq * Ring.inverse Dsq) * Ring.inverse L by noncomm_ring,
    Ring.mul_inverse_cancel _ hDsq, mul_one]

/-- Three-term recurrence for `meixnerPoly` (`lines 1074–1076`). -/
theorem meixnerPoly_recurrence (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : a ≠ 0) (k : ℕ) :
    Polynomial.C (meixnerA n β a (k + 1))ᴴ * meixnerPoly n β a (k + 1) +
      Polynomial.C (meixnerB n β a k) * meixnerPoly n β a k +
      (if 0 < k then Polynomial.C (meixnerA n β a k) * meixnerPoly n β a (k - 1) else 0) =
      meixnerPoly n β a k * Polynomial.X :=
  mvopPoly_recurrence (meixnerA n β a) (meixnerB n β a) k
    ((meixnerP_pow_action n hβ ha).2.2.2 (k + 1) (by omega)).2.2

/-- Exact degree `k` and invertible leading coefficient for `meixnerPoly n β a k`. -/
theorem meixnerPoly_natDegree_and_leadingCoeff (n : ℕ) [NeZero n] {β a : ℝ}
    (hβ : 0 < β) (ha : a ≠ 0) (k : ℕ) :
    (meixnerPoly n β a k).natDegree = k ∧ IsUnit (meixnerPoly n β a k).leadingCoeff :=
  mvopPoly_natDegree_and_leadingCoeff (meixnerA n β a) (meixnerB n β a) k
    (fun m hm _ ↦ ((meixnerP_pow_action n hβ ha).2.2.2 m hm).2.2)

/-- Uniqueness of `meixnerPoly` as the solution to the block three-term recurrence
(`lines 1072–1077`). -/
theorem meixnerPoly_unique (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : a ≠ 0)
    (Q : ℕ → Polynomial (Matrix (Fin n) (Fin n) ℂ)) (K : ℕ) (hQ0 : Q 0 = 1)
    (hrec : ∀ k, k < K → Polynomial.C (meixnerA n β a (k + 1))ᴴ * Q (k + 1) +
        Polynomial.C (meixnerB n β a k) * Q k +
        (if 0 < k then Polynomial.C (meixnerA n β a k) * Q (k - 1) else 0) = Q k * Polynomial.X) :
    ∀ k ≤ K, Q k = meixnerPoly n β a k :=
  mvopPoly_unique (meixnerA n β a) (meixnerB n β a) Q K
    (fun m hm _ ↦ ((meixnerP_pow_action n hβ ha).2.2.2 m hm).2.2) hQ0 hrec

/-- Evaluation formula `Π_k(θ_j) = (e_k, Φ_j)(e_0, Φ_j)⁻¹` (`lines 1072–1077`). -/
theorem meixnerPoly_eval_eq_matInner_mul_inv (n : ℕ) [NeZero n] {β a : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    (meixnerPoly n β a k).eval (meixnerTheta n β a hβ ha j) =
      matInner (n := n) (meixnerKetMod n k) (meixnerPhiMod n β a hβ ha j) *
        (matInner (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha j))⁻¹ := by
  have htr := recurrence_eq_mvopPoly_eval (meixnerA n β a) (meixnerB n β a)
    (fun r ↦ matInner (n := n) (meixnerKetMod n r) (meixnerPhiMod n β a hβ ha j))
    (meixnerBlockEig n β j) k (fun m hm _ ↦ ((meixnerP_pow_action n hβ ha.ne').2.2.2 m hm).2.2)
    (isUnit_matInner_meixnerKetMod_zero_phiMod n hβ ha j)
    (fun r _ ↦ meixnerP_pow_weak_recurrence n hβ ha j r) k le_rfl
  change _ = (meixnerPoly n β a k).eval (meixnerTheta n β a hβ ha j) * _ at htr
  rw [htr, mul_assoc, Matrix.nonsing_inv_eq_ringInverse,
    Ring.mul_inverse_cancel _ (isUnit_matInner_meixnerKetMod_zero_phiMod n hβ ha j), mul_one]

/-- Alternant evaluation formula `Π_k(θ_j) = R_k(j) L(j)⁻¹` (`line 1118`). -/
theorem meixnerPoly_eval_eq_alternantR_mul_inv (n : ℕ) [NeZero n] {β a : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    (meixnerPoly n β a k).eval (meixnerTheta n β a hβ ha j) =
      meixnerAlternantR n β (meixnerC a) k j * (meixnerAlternantL n β (meixnerC a) j)⁻¹ := by
  rw [meixnerPoly_eval_eq_matInner_mul_inv, Matrix.nonsing_inv_eq_ringInverse,
    Matrix.nonsing_inv_eq_ringInverse]
  exact (alternant_factorization_nat (meixnerKetMod n) (meixnerPhiMod n β a hβ ha)
    (meixnerAlternantS β (meixnerC a)) (meixnerWeight β (meixnerC a))
    (fun s ↦ (meixnerWeight_pos hβ (meixnerC_pos ha) s).le)
    (inner_meixnerPhiMod_ketMod n hβ ha)).2.2 k j
    (isUnit_meixnerAlternantL n hβ (meixnerC_pos ha) (meixnerC_lt_one a) j)
    (fun ℓ ↦ meixnerWeight_pos hβ (meixnerC_pos ha) _)

/-- Countable block-polynomial orthogonality `∑_j R_k(j) D(j) R_l(j)^ᴴ = δ_{k,l} I_n`. -/
theorem meixnerAlternantR_orthogonality (n : ℕ) [NeZero n] {β c : ℝ}
    (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1) (k l : ℕ) :
    HasSum (fun j : ℕ ↦ meixnerAlternantR n β c k j * diagW n (meixnerWeight β c) j *
        (meixnerAlternantR n β c l j)ᴴ) (if k = l then 1 else 0) := by
  refine alternantR_orthogonality_nat (meixnerAlternantS β c) (meixnerWeight β c) (fun a b ↦ ?_) k l
  have hs := Complex.ofRealCLM.hasSum ((hasSum_scalarMeixnerPoly_mul hβ hc0 hc1 a b).mul_left
    ((meixnerNorm β c a) ^ (-(1 / 2 : ℝ)) * (meixnerNorm β c b) ^ (-(1 / 2 : ℝ))))
  rw [show ((meixnerNorm β c a) ^ (-(1 / 2 : ℝ)) * (meixnerNorm β c b) ^ (-(1 / 2 : ℝ)) *
      (if a = b then (1 - c) ^ (-β) * ((a ! : ℝ) / ((ascPochhammer ℝ a).eval β * c ^ a))
        else 0)) = if a = b then 1 else 0 by
    split_ifs with hab
    · subst hab; rw [← Real.rpow_add (meixnerNorm_pos hβ hc0 hc1 a),
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, meixnerNorm_def,
        Real.rpow_neg (sub_pos.mpr hc1).le]; field_simp [(ascPochhammer_pos a β hβ).ne', hc0.ne',
        (Real.rpow_pos_of_pos (sub_pos.mpr hc1) β).ne']
    · simp] at hs
  simp only [apply_ite Complex.ofRealCLM, Complex.ofRealCLM_apply, Complex.ofReal_one,
    Complex.ofReal_zero] at hs
  refine hs.congr_fun fun r ↦ ?_
  simp only [meixnerAlternantS, meixnerWeight_def, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal
    (by rw [scalarMeixnerPoly_symm r a, scalarMeixnerPoly_symm r b]; ring)

/-- Infinite-series MVOP orthogonality `∑_{j=0}^∞ Π_k(θ_j) W(j) Π_l(θ_j)^ᴴ = δ_{k,l} I_n`
(`\label{eq:orth-meixner-nxn}`, `lines 1079–1080`). -/
theorem meixnerPoly_orthogonality (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (k l : ℕ) :
    HasSum (fun j : ℕ ↦ (meixnerPoly n β a k).eval (meixnerTheta n β a hβ ha j) *
        meixnerWeightMat n β a hβ ha j *
        ((meixnerPoly n β a l).eval (meixnerTheta n β a hβ ha j))ᴴ) (if k = l then 1 else 0) :=
  mvopPoly_orthogonality_nat (n := n) meixnerKetHilbertBasis (meixnerPhiHilbertBasis β a hβ ha)
    (fun m hm ↦ ((meixnerP_pow_action n hβ ha.ne').2.2.2 m hm).2.2)
    (fun j ↦ isUnit_matInner_meixnerKetMod_zero_phiMod n hβ ha j)
    (fun j r ↦ meixnerP_pow_weak_recurrence n hβ ha j r) k l

/-- Repaired difference equation (`lines 1083–1085`): dividing on the right by `(e_0, Φ_j)`
inserts `(e_0, Φ_j)⁻¹` on all three right-hand terms. -/
theorem meixnerPoly_diff_eq (n : ℕ) [NeZero n] {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    let M0 : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun r ↦ matInner (n := n) (meixnerKetMod n 0) (meixnerPhiMod n β a hβ ha r)
    let Pk : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun r ↦ (meixnerPoly n β a k).eval (meixnerTheta n β a hβ ha r)
    meixnerBlockEig n β k * Pk j =
      Pk (j + 1) * (M0 (j + 1) * meixnerA n β a (j + 1) * (M0 j)⁻¹) +
      Pk j * (M0 j * meixnerB n β a j * (M0 j)⁻¹) +
      (if 0 < j then Pk (j - 1) * (M0 (j - 1) * (meixnerA n β a j)ᴴ * (M0 j)⁻¹) else 0) := by
  intro M0 Pk; simp only [Matrix.nonsing_inv_eq_ringInverse]
  refine mvopPoly_diff_eq_of_dual_tridiag Pk M0
    (fun r ↦ matInner (n := n) (meixnerKetMod n k) (meixnerPhiMod n β a hβ ha r))
    (meixnerA n β a) (meixnerB n β a) (meixnerBlockEig n β k) j
    (isUnit_matInner_meixnerKetMod_zero_phiMod n hβ ha j) (fun r ↦ ?_)
    (meixnerH_pow_weak_tridiag n hβ ha k j)
  dsimp only [Pk, M0]; rw [meixnerPoly_eval_eq_matInner_mul_inv n hβ ha k r,
    Matrix.nonsing_inv_eq_ringInverse, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_matInner_meixnerKetMod_zero_phiMod n hβ ha r), mul_one]

/-- Erratum counterexample refuting the un-inverted difference equation (`lines 1083–1085`) at
`n = 2`, `β = 1`, `a = 1`, `k = 0`, `j = 0`: `(0, 0)` entry of the un-inverted RHS is
`(1/4)(1 - c^2) ≠ 1/4 = (Λ_0 Π_0(θ_0))_{0,0}`. -/
theorem meixner_diff_eq_uninverted_counterexample :
    let hβ : (0 : ℝ) < 1 := one_pos; let ha : (0 : ℝ) < 1 := one_pos
    let M0 : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun r ↦ matInner (n := 2) (meixnerKetMod 2 0) (meixnerPhiMod 2 1 1 hβ ha r)
    let P0 : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun r ↦ (meixnerPoly 2 1 1 0).eval (meixnerTheta 2 1 1 hβ ha r)
    meixnerBlockEig 2 1 0 * P0 0 ≠
      P0 1 * (M0 1 * meixnerA 2 1 1 1 * M0 0) + P0 0 * (M0 0 * meixnerB 2 1 1 0 * M0 0) := by
  intro hβ ha M0 P0 h_eq
  have hP0 : ∀ r, P0 r = 1 := fun r ↦ by simp [P0, meixnerPoly]
  have hdual := meixnerH_pow_weak_tridiag 2 hβ ha 0 0
  simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hdual
  change meixnerBlockEig 2 1 0 * M0 0 = M0 1 * meixnerA 2 1 1 1 + M0 0 * meixnerB 2 1 1 0 at hdual
  rw [hP0 1, hP0 0, one_mul, one_mul, mul_one, ← add_mul, ← hdual, mul_assoc] at h_eq
  let c : ℝ := meixnerC 1
  have hc0 : 0 < c := meixnerC_pos ha; have h1c : 0 < 1 - c := sub_pos.mpr (meixnerC_lt_one 1)
  have hentry : ∀ i l : Fin 2, M0 0 i l = ((scalarMeixnerPoly i.1 l.1 1 c *
      meixnerNorm 1 c i.1 ^ (-(1 / 2 : ℝ)) * meixnerWeight 1 c l.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
    fun i l ↦ by simpa [M0, matInner_fun_apply, meixnerAlternantS, Real.sqrt_eq_rpow, c] using
      inner_meixnerPhiMod_ketMod 2 hβ ha 0 0 i l
  have hinv : ∀ {x : ℝ}, 0 ≤ x → x⁻¹ ^ (-(2 : ℝ)⁻¹) = x ^ (2 : ℝ)⁻¹ := fun hx ↦ by
    rw [Real.rpow_neg (inv_nonneg.mpr hx), Real.inv_rpow hx, inv_inv]
  have h00 : M0 0 0 0 = (((1 - c) ^ (2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hentry 0 0]; simp [meixnerNorm_def, meixnerWeight_def, scalarMeixnerPoly_zero_left,
      hinv h1c.le]
  have h01 : M0 0 0 1 = (((1 - c) ^ (2 : ℝ)⁻¹ * c ^ (2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hentry 0 1]; simp [meixnerNorm_def, meixnerWeight_def, scalarMeixnerPoly_zero_left,
      ascPochhammer_one, hinv h1c.le]
  have h10 : M0 0 1 0 = (((1 - c) ^ (2 : ℝ)⁻¹ * c ^ (2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hentry 1 0]; simp [scalarMeixnerPoly_symm, scalarMeixnerPoly_zero_left, meixnerNorm_def,
      meixnerWeight_def, ascPochhammer_one, Real.mul_rpow (inv_nonneg.mpr hc0.le)
      (inv_nonneg.mpr h1c.le), hinv hc0.le, hinv h1c.le, mul_comm]
  have hsq : ∀ {x : ℝ}, 0 < x → x ^ (2 : ℝ)⁻¹ * x ^ (2 : ℝ)⁻¹ = x := fun hx ↦ by
    rw [← Real.rpow_add hx, show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
  have h00_eq := congr_fun (congr_fun h_eq 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, show meixnerBlockEig 2 1 0 0 1 = 0 by simp
      [meixnerBlockEig], show meixnerBlockEig 2 1 0 0 0 = ((1 / 4 : ℝ) : ℂ) by
      simp [meixnerBlockEig, meixnerLambda_def]; norm_num, Matrix.mul_apply, Fin.sum_univ_two,
    h00, h01, h10, zero_mul, add_zero] at h00_eq
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add] at h00_eq
  nlinarith [Complex.ofReal_injective h00_eq, sq_pos_of_pos hc0, hsq h1c, hsq hc0]

end MeixnerAlternantAndMVOP

/-! ### 3. Explicit $2 \times 2$ Meixner MVOP Formulas (`lines 1086–1125`) -/

section ExplicitTwoByTwo

/-- Explicit $2 \times 2$ alternant matrix `L(j)` (`lines 1087–1092`). -/
theorem meixnerAlternantL_two_eq (β c : ℝ) (j : ℕ) :
    meixnerAlternantL 2 β c j = Matrix.of
      ![![((meixnerNorm β c 0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
          ((meixnerNorm β c 0 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)],
        ![((scalarMeixnerPoly 1 (2 * j) β c * meixnerNorm β c 1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
          ((scalarMeixnerPoly 1 (2 * j + 1) β c *
            meixnerNorm β c 1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]] := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [meixnerAlternantL, alternantL_apply, meixnerAlternantS, scalarMeixnerPoly_zero_left]

/-- Explicit $2 \times 2$ inverse alternant matrix `L(j)⁻¹` (`lines 1094–1099`). -/
theorem meixnerAlternantL_two_inv_eq {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c) (hc1 : c < 1)
    (j : ℕ) :
    (meixnerAlternantL 2 β c j)⁻¹ = ((c * β / (c - 1) : ℝ) : ℂ) • Matrix.of
      ![![((meixnerNorm β c 0 ^ (1 / 2 : ℝ) * scalarMeixnerPoly 1 (2 * j + 1) β c : ℝ) : ℂ),
          ((-(meixnerNorm β c 1 ^ (1 / 2 : ℝ)) : ℝ) : ℂ)],
        ![((-(meixnerNorm β c 0 ^ (1 / 2 : ℝ) * scalarMeixnerPoly 1 (2 * j) β c) : ℝ) : ℂ),
          ((meixnerNorm β c 1 ^ (1 / 2 : ℝ) : ℝ) : ℂ)]] := by
  refine Matrix.inv_eq_right_inv ?_
  have hdiag : ∀ m : ℕ, (c * β / (c - 1)) *
      (meixnerNorm β c m ^ (-(1 / 2 : ℝ)) * meixnerNorm β c m ^ (1 / 2 : ℝ)) *
      (scalarMeixnerPoly 1 (2 * j + 1) β c - scalarMeixnerPoly 1 (2 * j) β c) = 1 := fun m ↦ by
    rw [← Real.rpow_add (meixnerNorm_pos hβ hc0 hc1 m), neg_add_cancel, Real.rpow_zero, mul_one,
      scalarMeixnerPoly_one_left, scalarMeixnerPoly_one_left]
    push_cast; field_simp [hc0.ne', hβ.ne', (sub_neg.mpr hc1).ne]; ring
  rw [meixnerAlternantL_two_eq]; ext r s
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, Fin.reduceEq,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  · exact congrArg Complex.ofReal (by linear_combination hdiag 0)
  · push_cast; ring
  · push_cast; ring
  · exact congrArg Complex.ofReal (by linear_combination hdiag 1)

/-- Explicit $2 \times 2$ weight factorization `W(j) = L(j) diag(w_{2j}, w_{2j+1}) L(j)^ᴴ`
(`line 1100`). -/
theorem meixnerWeightMat_two_eq {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (j : ℕ) :
    meixnerWeightMat 2 β a hβ ha j =
      meixnerAlternantL 2 β (meixnerC a) j *
        Matrix.diagonal ![(meixnerWeight β (meixnerC a) (2 * j) : ℂ),
          (meixnerWeight β (meixnerC a) (2 * j + 1) : ℂ)] *
        (meixnerAlternantL 2 β (meixnerC a) j)ᴴ := by
  rw [meixnerWeightMat_eq_alternant]; congr 2
  ext r s; fin_cases r <;> fin_cases s <;> simp [diagW_apply]

private lemma meixnerP_basis_rhoMinus (β a : ℝ) (m : ℕ) :
    meixnerP β a (finiteSupportBasis m) =
      ((-(Real.sinh a / 2 * meixnerRhoMinus β (m + 1)) : ℝ) : ℂ) • finiteSupportBasis (m + 1) +
      ((Real.cosh a * meixnerLambda β m : ℝ) : ℂ) • finiteSupportBasis m +
      ((-(Real.sinh a / 2 * meixnerRhoMinus β m) : ℝ) : ℂ) • finiteSupportBasis (m - 1) := by
  rw [meixnerP_basis, meixnerRhoPlus_eq_rhoMinus_succ]
  cases m with | zero => simp | succ r =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]; module

private lemma inner_meixnerP_sq (β a : ℝ) (t s : ℕ) :
    let cp := fun m ↦ -(Real.sinh a / 2 * meixnerRhoMinus β (m + 1))
    let c0 := fun m ↦ Real.cosh a * meixnerLambda β m
    let cm := fun m ↦ -(Real.sinh a / 2 * meixnerRhoMinus β m)
    let δ := fun p q : ℕ ↦ if p = q then (1 : ℝ) else 0
    ⟪finiteSupportBasis t, (meixnerP β a ^ 2) (finiteSupportBasis s)⟫_ℂ =
      ((cp t * cp s * δ (t + 1) (s + 1) + cp t * c0 s * δ (t + 1) s +
        cp t * cm s * δ (t + 1) (s - 1) + c0 t * cp s * δ t (s + 1) + c0 t * c0 s * δ t s +
        c0 t * cm s * δ t (s - 1) + cm t * cp s * δ (t - 1) (s + 1) +
        cm t * c0 s * δ (t - 1) s + cm t * cm s * δ (t - 1) (s - 1) : ℝ) : ℂ) := by
  intro cp c0 cm δ; rw [sq, mul_apply_eq_comp, ← meixnerP_isSymmetric β a,
    meixnerP_basis_rhoMinus, meixnerP_basis_rhoMinus]
  have hket : ∀ p q : ℕ, ⟪finiteSupportBasis p, finiteSupportBasis q⟫_ℂ = ((δ p q : ℝ) : ℂ) :=
    fun p q ↦ by simpa [δ, finiteSupportBasis_apply, apply_ite Complex.ofReal] using
      orthonormal_iff_ite.mp finiteSupportVec_orthonormal p q
  simp only [inner_add_left, inner_add_right,
    inner_smul_left (𝕜 := ℂ) (E := TauCeti.finiteSupportL2 ℂ),
    inner_smul_right (𝕜 := ℂ) (E := TauCeti.finiteSupportL2 ℂ), hket, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal (by dsimp only [cp, c0, cm]; ring)

private lemma inner_meixnerP_sq_diag (β a : ℝ) (t : ℕ) :
    ⟪finiteSupportBasis t, (meixnerP β a ^ 2) (finiteSupportBasis t)⟫_ℂ =
      ((Real.sinh a ^ 2 / 4 * (meixnerRhoMinus β t ^ 2 + meixnerRhoMinus β (t + 1) ^ 2) +
        Real.cosh a ^ 2 * meixnerLambda β t ^ 2 : ℝ) : ℂ) := by
  rw [inner_meixnerP_sq]; refine congrArg Complex.ofReal ?_; dsimp only
  cases t with | zero => simp; ring | succ m => simp [add_assoc]; ring

private lemma inner_meixnerP_sq_add_one (β a : ℝ) (t : ℕ) :
    ⟪finiteSupportBasis t, (meixnerP β a ^ 2) (finiteSupportBasis (t + 1))⟫_ℂ =
      ((-(Real.sinh a * Real.cosh a / 2 * (meixnerLambda β t * meixnerRhoMinus β (t + 1) +
        meixnerRhoMinus β (t + 1) * meixnerLambda β (t + 1))) : ℝ) : ℂ) := by
  rw [inner_meixnerP_sq]; refine congrArg Complex.ofReal ?_; dsimp only
  cases t with | zero => simp; ring | succ m => simp [add_assoc]; ring

private lemma inner_meixnerP_sq_add_two (β a : ℝ) (t : ℕ) :
    ⟪finiteSupportBasis t, (meixnerP β a ^ 2) (finiteSupportBasis (t + 2))⟫_ℂ =
      ((Real.sinh a ^ 2 / 4 * meixnerRhoMinus β (t + 2) * meixnerRhoMinus β (t + 1) : ℝ) : ℂ) := by
  rw [inner_meixnerP_sq]; refine congrArg Complex.ofReal ?_; dsimp only
  cases t with | zero => simp; ring | succ m => simp [add_assoc]; ring

/-- Explicit $2 \times 2$ upper-triangular matrix `A_k` (`k ≥ 1`, `lines 1101–1106`). -/
theorem meixnerA_two_eq (β a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    meixnerA 2 β a k = Matrix.of
      ![![((Real.sinh a ^ 2 / 4 * meixnerRhoMinus β (2 * k) *
            meixnerRhoMinus β (2 * k - 1) : ℝ) : ℂ),
          ((-(Real.sinh a * Real.cosh a / 2 * meixnerRhoMinus β (2 * k) *
            (meixnerLambda β (2 * k) + meixnerLambda β (2 * k - 1))) : ℝ) : ℂ)],
        ![0, ((Real.sinh a ^ 2 / 4 * meixnerRhoMinus β (2 * k) *
            meixnerRhoMinus β (2 * k + 1) : ℝ) : ℂ)]] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hk)
  have h21 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h20 : 2 * (m + 1) = 2 * m + 2 := by omega
  ext r c; simp only [meixnerA, Nat.succ_pos, ↓reduceIte, matInner_fun_apply, meixnerPn,
    LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply,
    meixnerE, complexNatBasisToModuleBasis_apply, Nat.add_sub_cancel]
  fin_cases r <;> fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · rw [show 2 * m + 0 = 2 * m by omega, h21, h20, add_zero, inner_meixnerP_sq_add_two]
  · rw [h21, h20, add_zero, show 2 * m + 2 = (2 * m + 1) + 1 by omega, inner_meixnerP_sq_add_one]
    exact congrArg Complex.ofReal (by ring)
  · rw [show 2 * m + 0 = 2 * m by omega, h20, inner_meixnerP_sq]
    refine (congrArg Complex.ofReal ?_).trans Complex.ofReal_zero
    dsimp only; simp only [mul_neg, neg_mul, neg_neg, Nat.add_right_cancel_iff, Nat.left_eq_add,
      OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, add_zero, add_tsub_cancel_right, mul_ite, mul_one,
      zero_add, Nat.pred_eq_succ_iff]
    split_ifs <;> first | contradiction | omega | ring
  · rw [h20, show 2 * m + 2 + 1 = (2 * m + 1) + 2 by omega, inner_meixnerP_sq_add_two]
    exact congrArg Complex.ofReal (by ring)

/-- Explicit $2 \times 2$ Hermitian matrix `B_k` (`lines 1109–1115`). -/
theorem meixnerB_two_eq (β a : ℝ) (k : ℕ) :
    meixnerB 2 β a k = Matrix.of
      ![![((Real.sinh a ^ 2 / 4 *
            (meixnerRhoMinus β (2 * k) ^ 2 + meixnerRhoMinus β (2 * k + 1) ^ 2) +
            Real.cosh a ^ 2 * meixnerLambda β (2 * k) ^ 2 : ℝ) : ℂ),
          ((-(Real.sinh a * Real.cosh a / 2 *
            (meixnerLambda β (2 * k) * meixnerRhoMinus β (2 * k + 1) +
              meixnerRhoMinus β (2 * k + 1) * meixnerLambda β (2 * k + 1))) : ℝ) : ℂ)],
        ![((-(Real.sinh a * Real.cosh a / 2 *
            (meixnerLambda β (2 * k) * meixnerRhoMinus β (2 * k + 1) +
              meixnerRhoMinus β (2 * k + 1) * meixnerLambda β (2 * k + 1))) : ℝ) : ℂ),
          ((Real.sinh a ^ 2 / 4 *
            (meixnerRhoMinus β (2 * k + 1) ^ 2 + meixnerRhoMinus β (2 * k + 2) ^ 2) +
            Real.cosh a ^ 2 * meixnerLambda β (2 * k + 1) ^ 2 : ℝ) : ℂ)]] := by
  have hsym2 : (meixnerP β a ^ 2).IsSymmetric := fun x y ↦ by
    simp only [sq, mul_apply_eq_comp]; rw [meixnerP_isSymmetric, meixnerP_isSymmetric]
  ext r c; simp only [meixnerB, matInner_fun_apply, meixnerPn, LinearMap.mapMatrixModule_apply,
    LinearMap.compLeft_apply, Function.comp_apply, meixnerE, complexNatBasisToModuleBasis_apply]
  fin_cases r <;> fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  · simpa using inner_meixnerP_sq_diag β a (2 * k)
  · rw [add_zero, ← inner_conj_symm, hsym2, inner_meixnerP_sq_add_one, Complex.conj_ofReal]
  · simpa using inner_meixnerP_sq_add_one β a (2 * k)
  · simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using inner_meixnerP_sq_diag β a (2 * k + 1)

/-- Explicit $2 \times 2$ block polynomial matrix `R_k(j)` (`lines 1118–1124`, correcting
`(c, ν)` to `(β, c)`). -/
theorem meixnerAlternantR_two_eq (β c : ℝ) (k j : ℕ) :
    meixnerAlternantR 2 β c k j = Matrix.of
      ![![((scalarMeixnerPoly (2 * k) (2 * j) β c *
            meixnerNorm β c (2 * k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
          ((scalarMeixnerPoly (2 * k) (2 * j + 1) β c *
            meixnerNorm β c (2 * k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)],
        ![((scalarMeixnerPoly (2 * k + 1) (2 * j) β c *
            meixnerNorm β c (2 * k + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ),
          ((scalarMeixnerPoly (2 * k + 1) (2 * j + 1) β c *
            meixnerNorm β c (2 * k + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]] := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [meixnerAlternantR, alternantR_apply, meixnerAlternantS]

/-- Explicit $2 \times 2$ alternant evaluation formula `Π_k(θ_j) = R_k(j) L(j)⁻¹` (`line 1118`). -/
theorem meixnerPoly_two_eval_eq {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (k j : ℕ) :
    (meixnerPoly 2 β a k).eval (meixnerTheta 2 β a hβ ha j) =
      meixnerAlternantR 2 β (meixnerC a) k j * (meixnerAlternantL 2 β (meixnerC a) j)⁻¹ :=
  meixnerPoly_eval_eq_alternantR_mul_inv 2 hβ ha k j

end ExplicitTwoByTwo

end Papers.arxiv_2510_25948
