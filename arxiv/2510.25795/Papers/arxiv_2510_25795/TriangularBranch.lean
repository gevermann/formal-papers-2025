module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Vera, "Trivial Isochronous Centers in
   Odd Degrees: a Two--Branch Picture", arXiv:2510.25795 (v1), https://arxiv.org/abs/2510.25795v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25795.Defs

/-!
# Triangular Branch in Every Odd Degree

Formalizes Section 2 (`\label{thm:triangular}`, lines 104–133) of
J. A. Vera, *"Trivial Isochronous Centers in Odd Degrees: a Two--Branch Picture"*
(`arXiv:2510.25795v1`), on canonical carriers from
`PaperLib.Dynamics.PlanarCenter.TrivialIsochronous` and
`PaperLib.RingTheory.Jacobian.PolyMap`:

For any integer `k ≥ 2`, real coefficients `c₂, …, c_k`, and `λ ∈ ℝ`, the polynomial map
`f = (f₁, f₂)` defined by
`f₁(x, y) = x + ∑_{i=2}^k c_i y^i`, `f₂(x, y) = y + λ f₁(x, y)`
satisfies `det Df ≡ 1` and `f(0, 0) = (0, 0)`, so `H = (f₁² + f₂²) / 2` generates a trivial
isochronous center at `(0, 0)` of period `2π`. Moreover, `(f₁, f₂)` admits the explicit
polynomial inverse `(u - ∑_{i=2}^k c_i (v - λ u)^i, v - λ u)`, making the center globally
isochronous on `ℝ × ℝ`. When the top coefficient satisfies `c_k ≠ 0`, `deg f₁ = k`, `deg H = 2k`,
and the Hamiltonian vector field `(-∂_y H, ∂_x H)` has odd degree `n = 2k - 1 ≥ 3`.

## Main declarations

- `Papers.arxiv_2510_25795.jacobian_triangularF_eq_one`: `(jacobianMatrix ![f₁, f₂]).det = 1`.
- `Papers.arxiv_2510_25795.isTrivialIsochronousCenterPoly_triangular`,
  `Papers.arxiv_2510_25795.isTrivialIsochronousCenter_triangular`,
  `Papers.arxiv_2510_25795.isPlanarIsochronousCenter_triangular`:
  local trivial isochrony and `IsPlanarIsochronousCenter` at `(0, 0)` of period `2π`.
- `Papers.arxiv_2510_25795.isPolyInverse_triangular`,
  `Papers.arxiv_2510_25795.hasPolyInverse_triangular`,
  `Papers.arxiv_2510_25795.triangularMap_bijective`,
  `Papers.arxiv_2510_25795.isGlobalTrivialIsochronousCenter_triangular`,
  `Papers.arxiv_2510_25795.isGlobalPlanarIsochronousCenter_triangular`:
  explicit polynomial inverse, global bijectivity, and `IsGlobalPlanarIsochronousCenter`.
- `Papers.arxiv_2510_25795.totalDegree_and_systemDegree_triangularHamiltonian`,
  `Papers.arxiv_2510_25795.triangular_branch_isGlobalIsochronousCenter`,
  `Papers.arxiv_2510_25795.exists_triangular_isTrivialIsochronousCenter_of_odd_ge_three`:
  exact degree counts (`deg H = 2k`, `planarHamiltonianSystemDegree H = 2k - 1` under `2 ≤ k` and
  `c k ≠ 0`) and realization in every odd degree `n ≥ 3`.
- `Papers.arxiv_2510_25795.triangular_cubic_normalForm`,
  `Papers.arxiv_2510_25795.triangular_quintic_normalForm`:
  explicit cubic (`k = 2`, degree `3`) and quintic (`k = 3`, degree `5`) normal forms.
- `Papers.arxiv_2510_25795.triangularHamiltonian_zero_coeff_systemDegree`:
  boundary degeneracy witness showing necessity of `c k ≠ 0`.
-/

public section

namespace Papers.arxiv_2510_25795

open MvPolynomial Dynamics

/-! ### 1. Partial Derivatives and Jacobian Determinant -/

/-- Partial derivative `∂_x f₁ = 1` for the triangular branch. -/
theorem pderiv_zero_triangularF1 (k : ℕ) (c : ℕ → ℝ) :
    pderiv 0 (triangularF1 k c) = 1 := by
  rw [triangularF1_def, polyX_def, polyY_def, map_add, pderiv_X_self, map_sum]
  have hsum :
      ∑ i ∈ Finset.Icc 2 k,
        pderiv 0 (C (c i) * (X 1 : MvPolynomial (Fin 2) ℝ) ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [pderiv_C_mul, Derivation.leibniz_pow,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero, smul_zero, mul_zero]
  rw [hsum, add_zero]

/-- Partial derivative `∂_x f₂ = λ` for the triangular branch. -/
theorem pderiv_zero_triangularF2 (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    pderiv 0 (triangularF2 k c lam) = C lam := by
  rw [triangularF2_def, polyY_def, map_add,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, pderiv_C_mul,
    pderiv_zero_triangularF1, mul_one]

/-- Partial derivative `∂_y f₂ = 1 + λ ∂_y f₁` for the triangular branch. -/
theorem pderiv_one_triangularF2 (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    pderiv 1 (triangularF2 k c lam) = 1 + C lam * pderiv 1 (triangularF1 k c) := by
  rw [triangularF2_def, polyY_def, map_add, pderiv_X_self, pderiv_C_mul]

/-- The planar Jacobian determinant of the triangular map `(f₁, f₂)` is identically `1`. -/
theorem jacobian_triangularF_eq_one (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    (jacobianMatrix ![triangularF1 k c, triangularF2 k c lam]).det = 1 := by
  simp only [Matrix.det_fin_two, jacobianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    pderiv_zero_triangularF1, pderiv_zero_triangularF2, pderiv_one_triangularF2]
  ring

/-! ### 2. Origin Vanishing and Genuine Planar Isochronous Center -/

/-- `f₁(0, 0) = 0` for the triangular branch. -/
theorem triangularF1_eval_zero (k : ℕ) (c : ℕ → ℝ) :
    evalPlanar (triangularF1 k c) (0, 0) = 0 := by
  rw [evalPlanar_triangularF1, zero_add]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [zero_pow (by omega : i ≠ 0), mul_zero]

/-- `f₂(0, 0) = 0` for the triangular branch. -/
theorem triangularF2_eval_zero (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    evalPlanar (triangularF2 k c lam) (0, 0) = 0 := by
  rw [evalPlanar_triangularF2, triangularF1_eval_zero]
  ring

/-- `H(0, 0) = 0` for the triangular branch Hamiltonian. -/
theorem triangularHamiltonian_eval_zero (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    evalPlanar (triangularHamiltonian k c lam) (0, 0) = 0 := by
  rw [evalPlanar_triangularHamiltonian, triangularF1_eval_zero, triangularF2_eval_zero]
  ring

/-- The triangular Hamiltonian satisfies `IsTrivialIsochronousCenterPoly` for all `k`, `c`,
and `λ`. -/
theorem isTrivialIsochronousCenterPoly_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    IsTrivialIsochronousCenterPoly (triangularHamiltonian k c lam)
      (triangularF1 k c) (triangularF2 k c lam) :=
  isTrivialIsochronousCenterPoly_iff.mpr
    ⟨triangularHamiltonian_eval_zero k c lam,
      triangularHamiltonian_def k c lam,
      jacobian_triangularF_eq_one k c lam,
      triangularF1_eval_zero k c,
      triangularF2_eval_zero k c lam⟩

/-- The triangular Hamiltonian generates a trivial isochronous center at `(0, 0)`. -/
theorem isTrivialIsochronousCenter_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    IsTrivialIsochronousCenter (triangularHamiltonian k c lam) :=
  isTrivialIsochronousCenter_iff.mpr
    ⟨triangularF1 k c, triangularF2 k c lam, isTrivialIsochronousCenterPoly_triangular k c lam⟩

/-- The Hamiltonian vector field of `triangularHamiltonian k c lam` has a genuine planar
isochronous center at `(0, 0)` on `Set.univ` of period `2 * Real.pi`. -/
theorem isPlanarIsochronousCenter_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    IsPlanarIsochronousCenter
      (planarHamiltonianFieldEval (triangularHamiltonian k c lam)) Set.univ (0, 0)
      (2 * Real.pi) :=
  (isTrivialIsochronousCenterPoly_triangular k c lam).isPlanarIsochronousCenter

/-! ### 3. Polynomial Inverse and Global Isochronous Center -/

/-- Left inverse property of `(triangularInv1, triangularInv2)` for `(f₁, f₂)` on `ℝ × ℝ`. -/
theorem triangularMap_leftInverse (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    (evalPlanar (triangularInv1 k c lam)
        (evalPlanar (triangularF1 k c) p, evalPlanar (triangularF2 k c lam) p),
      evalPlanar (triangularInv2 lam)
        (evalPlanar (triangularF1 k c) p, evalPlanar (triangularF2 k c lam) p)) = p := by
  have hy :
      evalPlanar (triangularF2 k c lam) p - lam * evalPlanar (triangularF1 k c) p = p.2 := by
    rw [evalPlanar_triangularF2]
    ring
  ext
  · rw [evalPlanar_triangularInv1, hy, evalPlanar_triangularF1]
    ring
  · rw [evalPlanar_triangularInv2]
    exact hy

/-- Right inverse property of `(triangularInv1, triangularInv2)` for `(f₁, f₂)` on `ℝ × ℝ`. -/
theorem triangularMap_rightInverse (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) (q : ℝ × ℝ) :
    (evalPlanar (triangularF1 k c)
        (evalPlanar (triangularInv1 k c lam) q, evalPlanar (triangularInv2 lam) q),
      evalPlanar (triangularF2 k c lam)
        (evalPlanar (triangularInv1 k c lam) q, evalPlanar (triangularInv2 lam) q)) = q := by
  have hx :
      evalPlanar (triangularF1 k c)
        (evalPlanar (triangularInv1 k c lam) q, evalPlanar (triangularInv2 lam) q) = q.1 := by
    rw [evalPlanar_triangularF1, evalPlanar_triangularInv1, evalPlanar_triangularInv2]
    ring
  ext
  · exact hx
  · rw [evalPlanar_triangularF2, hx, evalPlanar_triangularInv2]
    ring

/-- The polynomial pair `(triangularInv1, triangularInv2)` is a two-sided polynomial inverse to
`(triangularF1, triangularF2)`. -/
theorem isPolyInverse_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    IsPolyInverse ![triangularF1 k c, triangularF2 k c lam]
      ![triangularInv1 k c lam, triangularInv2 lam] := by
  rw [isPolyInverse_iff_eval]
  constructor
  · intro x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have harg : (fun j : Fin 2 ↦ eval x (![triangularF1 k c, triangularF2 k c lam] j)) =
        ![evalPlanar (triangularF1 k c) (x 0, x 1),
          evalPlanar (triangularF2 k c lam) (x 0, x 1)] := by
      ext j
      fin_cases j <;> simp [evalPlanar_def, ← hx]
    have hleft := triangularMap_leftInverse k c lam (x 0, x 1)
    ext i
    rw [harg]
    fin_cases i
    · simpa [evalPlanar_def] using congrArg Prod.fst hleft
    · simpa [evalPlanar_def] using congrArg Prod.snd hleft
  · intro y
    have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    have harg : (fun j : Fin 2 ↦ eval y (![triangularInv1 k c lam, triangularInv2 lam] j)) =
        ![evalPlanar (triangularInv1 k c lam) (y 0, y 1),
          evalPlanar (triangularInv2 lam) (y 0, y 1)] := by
      ext j
      fin_cases j <;> simp [evalPlanar_def, ← hy]
    have hright := triangularMap_rightInverse k c lam (y 0, y 1)
    ext i
    rw [harg]
    fin_cases i
    · simpa [evalPlanar_def] using congrArg Prod.fst hright
    · simpa [evalPlanar_def] using congrArg Prod.snd hright

/-- The triangular map `(f₁, f₂)` admits a polynomial inverse. -/
theorem hasPolyInverse_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    HasPolyInverse ![triangularF1 k c, triangularF2 k c lam] :=
  (hasPolyInverse_def _).mpr
    ⟨![triangularInv1 k c lam, triangularInv2 lam], isPolyInverse_triangular k c lam⟩

/-- The triangular map `(x, y) ↦ (f₁(x, y), f₂(x, y))` is globally bijective on `ℝ × ℝ`. -/
theorem triangularMap_bijective (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    Function.Bijective (fun p : ℝ × ℝ ↦
      (evalPlanar (triangularF1 k c) p, evalPlanar (triangularF2 k c lam) p)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ (evalPlanar (triangularInv1 k c lam) q, evalPlanar (triangularInv2 lam) q),
      triangularMap_leftInverse k c lam,
      triangularMap_rightInverse k c lam⟩

/-- The triangular map `(x, y) ↦ (f₁(x, y), f₂(x, y))` is globally injective on `ℝ × ℝ`. -/
theorem triangularMap_injective (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    Function.Injective (fun p : ℝ × ℝ ↦
      (evalPlanar (triangularF1 k c) p, evalPlanar (triangularF2 k c lam) p)) :=
  (triangularMap_bijective k c lam).injective

/-- The triangular Hamiltonian generates a global trivial isochronous center. -/
theorem isGlobalTrivialIsochronousCenter_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    IsGlobalTrivialIsochronousCenter (triangularHamiltonian k c lam) :=
  isGlobalTrivialIsochronousCenter_iff.mpr
    ⟨triangularF1 k c, triangularF2 k c lam,
      isTrivialIsochronousCenterPoly_triangular k c lam,
      triangularMap_injective k c lam⟩

/-- The Hamiltonian vector field of `triangularHamiltonian k c lam` has a global planar
isochronous center at `(0, 0)` of period `2 * Real.pi`. -/
theorem isGlobalPlanarIsochronousCenter_triangular (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    IsGlobalPlanarIsochronousCenter
      (planarHamiltonianFieldEval (triangularHamiltonian k c lam)) (0, 0) (2 * Real.pi) :=
  IsTrivialIsochronousCenterPoly.isGlobalPlanarIsochronousCenter_of_isPolyInverse
    (isTrivialIsochronousCenterPoly_triangular k c lam)
    (isPolyInverse_triangular k c lam)

/-! ### 4. Degree Counting, Odd-Degree Realization, and Normal Forms -/

private lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin 2) ℝ) (d : ℕ) (hF : ∀ i ∈ s, (F i).totalDegree ≤ d) :
    (∑ i ∈ s, F i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact hF a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)

/-- Upper bound `deg f₁ ≤ k` for `k ≥ 1`. -/
theorem totalDegree_triangularF1_le {k : ℕ} (hk : 1 ≤ k) (c : ℕ → ℝ) :
    (triangularF1 k c).totalDegree ≤ k := by
  rw [triangularF1_def, polyX_def, polyY_def]
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · simpa [totalDegree_X] using hk
  · refine totalDegree_finset_sum_le _ _ k fun i hi ↦ ?_
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    refine le_trans (totalDegree_mul _ _) ?_
    have hpow : ((X 1 : MvPolynomial (Fin 2) ℝ) ^ i).totalDegree ≤ i := by simp
    have hc0 : (C (c i) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C _
    omega

/-- When `2 ≤ k` and `c k ≠ 0`, `f₁` has exact total degree `k`. -/
theorem totalDegree_triangularF1 {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℝ} (hc : c k ≠ 0) :
    (triangularF1 k c).totalDegree = k := by
  refine le_antisymm (totalDegree_triangularF1_le (by omega) c) ?_
  set s := Finsupp.single (1 : Fin 2) k
  have hcoeff : (triangularF1 k c).coeff s = c k := by
    rw [triangularF1_def, polyX_def, polyY_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_X]
    have hs_ne : Finsupp.single (0 : Fin 2) 1 ≠ s := by
      intro h
      have := DFunLike.congr_fun h 1
      simp [s] at this
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne, zero_add, coeff_sum, Finset.sum_eq_single k]
    · rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · intro i _ hik
      rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial, ite_eq_right_iff.mpr, mul_zero]
      intro h
      have := DFunLike.congr_fun h 1
      simp only [Finsupp.single_eq_same, s] at this
      exact absurd (hik this) (by decide)
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hnot
  have hmem : s ∈ (triangularF1 k c).support := mem_support_iff.mpr (by rw [hcoeff]; exact hc)
  have hdeg_s : s.sum (fun _ e ↦ e) = k := by simp [s]
  calc k = s.sum (fun _ e ↦ e) := hdeg_s.symm
    _ ≤ (triangularF1 k c).totalDegree :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem

/-- When `2 ≤ k` and `c k ≠ 0`, `max (deg f₁) (deg f₂) = k` for every `λ ∈ ℝ`. -/
theorem max_totalDegree_triangularF {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℝ} (hc : c k ≠ 0)
    (lam : ℝ) :
    max (triangularF1 k c).totalDegree (triangularF2 k c lam).totalDegree = k := by
  have hf1 : (triangularF1 k c).totalDegree = k := totalDegree_triangularF1 hk hc
  have hf2_le : (triangularF2 k c lam).totalDegree ≤ k := by
    rw [triangularF2_def, polyY_def]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · simpa [totalDegree_X] using (show 1 ≤ k by omega)
    · refine le_trans (totalDegree_mul _ _) ?_
      rw [totalDegree_C, hf1, zero_add]
  omega

/-- When `2 ≤ k` and `c k ≠ 0`, the triangular Hamiltonian has total degree `2k` and generates a
Hamiltonian vector field of odd degree `n = 2k - 1`. -/
theorem totalDegree_and_systemDegree_triangularHamiltonian {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℝ}
    (hc : c k ≠ 0) (lam : ℝ) :
    (triangularHamiltonian k c lam).totalDegree = 2 * k ∧
      planarHamiltonianSystemDegree (triangularHamiltonian k c lam) = 2 * k - 1 := by
  obtain ⟨_, hH, hsys⟩ := totalDegree_and_systemDegree_of_isTrivialIsochronousCenterPoly
    (isTrivialIsochronousCenterPoly_triangular k c lam)
  rw [max_totalDegree_triangularF hk hc lam] at hH hsys
  exact ⟨hH, hsys⟩

/-- Full statement of `\label{thm:triangular}`: for every `k ≥ 2`, `c : ℕ → ℝ` with `c k ≠ 0`,
and `λ ∈ ℝ`, the triangular map has `det Df = 1` and polynomial inverse, and `H` generates a
global trivial planar isochronous center at `(0, 0)` of period `2π`, total degree `2k`, and odd
system degree `2k - 1`. -/
theorem triangular_branch_isGlobalIsochronousCenter {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℝ}
    (hc : c k ≠ 0) (lam : ℝ) :
    (jacobianMatrix ![triangularF1 k c, triangularF2 k c lam]).det = 1 ∧
      HasPolyInverse ![triangularF1 k c, triangularF2 k c lam] ∧
      IsTrivialIsochronousCenter (triangularHamiltonian k c lam) ∧
      IsGlobalTrivialIsochronousCenter (triangularHamiltonian k c lam) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (triangularHamiltonian k c lam)) (0, 0) (2 * Real.pi) ∧
      (triangularHamiltonian k c lam).totalDegree = 2 * k ∧
      planarHamiltonianSystemDegree (triangularHamiltonian k c lam) = 2 * k - 1 := by
  obtain ⟨hdeg, hsys⟩ := totalDegree_and_systemDegree_triangularHamiltonian hk hc lam
  exact ⟨jacobian_triangularF_eq_one k c lam,
    hasPolyInverse_triangular k c lam,
    isTrivialIsochronousCenter_triangular k c lam,
    isGlobalTrivialIsochronousCenter_triangular k c lam,
    isGlobalPlanarIsochronousCenter_triangular k c lam,
    hdeg, hsys⟩

/-- For every odd integer `n ≥ 3`, there exists a globally bijective trivial isochronous center
of system degree `n` arising from the triangular branch. -/
theorem exists_triangular_isTrivialIsochronousCenter_of_odd_ge_three {n : ℕ} (hn3 : 3 ≤ n)
    (hodd : n % 2 = 1) :
    ∃ (k : ℕ) (c : ℕ → ℝ) (lam : ℝ),
      2 ≤ k ∧ c k ≠ 0 ∧
      IsTrivialIsochronousCenter (triangularHamiltonian k c lam) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (triangularHamiltonian k c lam)) (0, 0) (2 * Real.pi) ∧
      Function.Bijective (fun p : ℝ × ℝ ↦
        (evalPlanar (triangularF1 k c) p, evalPlanar (triangularF2 k c lam) p)) ∧
      planarHamiltonianSystemDegree (triangularHamiltonian k c lam) = n := by
  refine ⟨(n + 1) / 2, fun _ ↦ 1, 0, by omega, by norm_num,
    isTrivialIsochronousCenter_triangular _ _ _,
    isGlobalPlanarIsochronousCenter_triangular _ _ _,
    triangularMap_bijective _ _ _, ?_⟩
  have hsys := (totalDegree_and_systemDegree_triangularHamiltonian (c := fun _ ↦ 1)
    (by omega : 2 ≤ (n + 1) / 2) (by norm_num : (1 : ℝ) ≠ 0) 0).2
  omega

/-- Explicit formula for `f₁` in the cubic (`k = 2`) triangular normal form. -/
theorem triangularF1_two (c : ℕ → ℝ) :
    triangularF1 2 c = polyX + C (c 2) * polyY ^ 2 := by
  rw [triangularF1_def, show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton]

/-- Explicit formula for `f₂` in the cubic (`k = 2`) triangular normal form. -/
theorem triangularF2_two (c : ℕ → ℝ) (lam : ℝ) :
    triangularF2 2 c lam = polyY + C lam * (polyX + C (c 2) * polyY ^ 2) := by
  rw [triangularF2_def, triangularF1_two]

/-- Cubic normal form corollary (`k = 2`, system degree `3`): when `c 2 ≠ 0`, the triangular
branch reproduces the cubic global trivial isochronous center. -/
theorem triangular_cubic_normalForm {c : ℕ → ℝ} (hc : c 2 ≠ 0) (lam : ℝ) :
    triangularF1 2 c = polyX + C (c 2) * polyY ^ 2 ∧
      triangularF2 2 c lam = polyY + C lam * (polyX + C (c 2) * polyY ^ 2) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (triangularHamiltonian 2 c lam)) (0, 0) (2 * Real.pi) ∧
      (triangularHamiltonian 2 c lam).totalDegree = 4 ∧
      planarHamiltonianSystemDegree (triangularHamiltonian 2 c lam) = 3 := by
  obtain ⟨_, _, _, _, hglob, hdeg, hsys⟩ :=
    triangular_branch_isGlobalIsochronousCenter (k := 2) (by decide) hc lam
  exact ⟨triangularF1_two c, triangularF2_two c lam, hglob, hdeg, hsys⟩

/-- Explicit formula for `f₁` in the quintic (`k = 3`) triangular normal form. -/
theorem triangularF1_three (c : ℕ → ℝ) :
    triangularF1 3 c = polyX + C (c 2) * polyY ^ 2 + C (c 3) * polyY ^ 3 := by
  rw [triangularF1_def, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  ring

/-- Explicit formula for `f₂` in the quintic (`k = 3`) triangular normal form. -/
theorem triangularF2_three (c : ℕ → ℝ) (lam : ℝ) :
    triangularF2 3 c lam =
      polyY + C lam * (polyX + C (c 2) * polyY ^ 2 + C (c 3) * polyY ^ 3) := by
  rw [triangularF2_def, triangularF1_three]

/-- Quintic normal form corollary (`k = 3`, system degree `5`): when `c 3 ≠ 0`, the triangular
branch reproduces the quintic global trivial isochronous center. -/
theorem triangular_quintic_normalForm {c : ℕ → ℝ} (hc : c 3 ≠ 0) (lam : ℝ) :
    triangularF1 3 c = polyX + C (c 2) * polyY ^ 2 + C (c 3) * polyY ^ 3 ∧
      triangularF2 3 c lam =
        polyY + C lam * (polyX + C (c 2) * polyY ^ 2 + C (c 3) * polyY ^ 3) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (triangularHamiltonian 3 c lam)) (0, 0) (2 * Real.pi) ∧
      (triangularHamiltonian 3 c lam).totalDegree = 6 ∧
      planarHamiltonianSystemDegree (triangularHamiltonian 3 c lam) = 5 := by
  obtain ⟨_, _, _, _, hglob, hdeg, hsys⟩ :=
    triangular_branch_isGlobalIsochronousCenter (k := 3) (by decide) hc lam
  exact ⟨triangularF1_three c, triangularF2_three c lam, hglob, hdeg, hsys⟩

/-- Boundary zero-coefficient witness: when `c = 0`, `k = 2`, and `λ = 0` (violating the
non-degeneracy condition `c k ≠ 0`), the triangular Hamiltonian reduces to `(x² + y²) / 2` and
has `planarHamiltonianSystemDegree H = 1 ≠ 2 * 2 - 1`. -/
theorem triangularHamiltonian_zero_coeff_systemDegree :
    planarHamiltonianSystemDegree (triangularHamiltonian 2 (fun _ ↦ 0) 0) = 1 ∧
      planarHamiltonianSystemDegree (triangularHamiltonian 2 (fun _ ↦ 0) 0) ≠ 2 * 2 - 1 := by
  obtain ⟨_, _, hsys⟩ := totalDegree_and_systemDegree_of_isTrivialIsochronousCenterPoly
    (isTrivialIsochronousCenterPoly_triangular 2 (fun _ ↦ 0) 0)
  have hf1 : (triangularF1 2 (fun _ ↦ 0)).totalDegree = 1 := by
    have heq : triangularF1 2 (fun _ ↦ 0) = polyX := by
      rw [triangularF1_def]
      simp
    rw [heq, polyX_def, totalDegree_X]
  have hf2 : (triangularF2 2 (fun _ ↦ 0) 0).totalDegree = 1 := by
    have heq : triangularF2 2 (fun _ ↦ 0) 0 = polyY := by
      rw [triangularF2_def]
      simp
    rw [heq, polyY_def, totalDegree_X]
  rw [hf1, hf2] at hsys
  have h1 : planarHamiltonianSystemDegree (triangularHamiltonian 2 (fun _ ↦ 0) 0) = 1 := by
    simpa using hsys
  exact ⟨h1, by omega⟩

end Papers.arxiv_2510_25795
