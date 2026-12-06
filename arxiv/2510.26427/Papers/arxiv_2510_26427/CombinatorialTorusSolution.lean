module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Sushch, "On a semi-discrete model
   of Maxwell's equations in three and two dimensions", arXiv:2510.26427 (v1),
   https://arxiv.org/abs/2510.26427, DOI: https://doi.org/10.3390/sym17122123. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2510_26427.CombinatorialTorus

/-!
# Analytical Solution of Semi-Discrete Maxwell's Equations on the Combinatorial Torus

Continuation of Section 4 of Volodymyr Sushch, *On a semi-discrete model of Maxwell's equations in
three and two dimensions* (`arXiv:2510.26427v1`), establishing:

- Periodic embedding equivalence between semi-discrete Maxwell's equations on $C(T)$ and $C(2)$
  (`isSemiDiscreteMaxwellTorus_iff_2d`), together with intertwining of $\ast$ on $0$- and $2$-forms
  (`torusToForm2D_star0`, `torusToForm2D_star2`).
- Explicit component-wise equations on the $2 \times 2$ combinatorial torus for Faraday's law
  (Eq. (4.11), `Maxwell_arxiv.tex:795–800`), electric Gauss's law (Eq. (4.12),
  `Maxwell_arxiv.tex:802–807`), Ampère's law (Eq. (4.13), `Maxwell_arxiv.tex:809–818`), and the
  constitutive relations (Eqs. (4.14)–(4.15), `Maxwell_arxiv.tex:821–829`).
- Explicit reduced row echelon form `matM1Rref` of the constraint matrix $\mathcal{M}_1$ via an
  invertible row-operation matrix `matM1RowOp`.
- Complex conjugate eigenvector verification for $\mathcal{M}_2$ at eigenvalues
  $\lambda = \pm 2\sqrt{2}i$.
- Full $12$-component ODE and Maxwell solution theorems (`torusGeneralSolution12_solves_ode`,
  `torusGeneralSolution12_solves_maxwell`), global uniqueness and completeness
  (`maxwellTorus_general_solution_complete`), and a non-zero time-varying witness
  (`maxwellTorus_nonvacuous`).
-/

public section

namespace Papers.arxiv_2510_26427

private lemma zmod2_sub_one' (x : ZMod 2) : x - 1 = x + 1 := by
  fin_cases x <;> rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private lemma gridToTorus_repr (p : TorusIdx) :
    gridToTorus ((p.1.val : ℤ), (p.2.val : ℤ)) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

/-! ### Periodic Embedding Equivalence Between $C(T)$ and $C(2)$ -/

/-- Intertwining of the periodic embedding with the discrete Hodge star on $0$-forms:
$\ast(\iota_0 H) = \iota_2(\ast H)$. -/
theorem torusToForm2D_star0 (H : TorusForm0) :
    star2D0 (torusToForm2D0 H) = torusToForm2D2 (starTorus0 H) := rfl

/-- Intertwining of the periodic embedding with the discrete Hodge star on $2$-forms:
$\ast(\iota_2 B) = \iota_0(\ast B)$. -/
theorem torusToForm2D_star2 (B : TorusForm2) :
    star2D2 (torusToForm2D2 B) = torusToForm2D0 (starTorus2 B) := by
  ext ⟨k, s⟩
  simp [zmod2_sub_one']

private lemma torusToForm2D0_injective : Function.Injective torusToForm2D0 := by
  intro H₁ H₂ h
  ext p
  simpa only [torusToForm2D0_apply, gridToTorus_repr] using
    congr_fun h ((p.1.val : ℤ), (p.2.val : ℤ))

private lemma torusToForm2D1_injective : Function.Injective torusToForm2D1 := by
  intro E₁ E₂ h
  ext p
  · simpa only [torusToForm2D1_c1, gridToTorus_repr] using
      congr_fun (congr_arg Form2D1.c1 h) ((p.1.val : ℤ), (p.2.val : ℤ))
  · simpa only [torusToForm2D1_c2, gridToTorus_repr] using
      congr_fun (congr_arg Form2D1.c2 h) ((p.1.val : ℤ), (p.2.val : ℤ))

private lemma torusToForm2D2_injective : Function.Injective torusToForm2D2 := by
  intro B₁ B₂ h
  ext p
  simpa only [torusToForm2D2_apply, gridToTorus_repr] using
    congr_fun h ((p.1.val : ℤ), (p.2.val : ℤ))

/-- Equivalence between semi-discrete Maxwell's equations on the combinatorial torus $C(T)$ and
the periodic lift to the $2$-dimensional plane complex $K(2)$. -/
theorem isSemiDiscreteMaxwellTorus_iff_2d
    (E : ℝ → TorusForm1) (H : ℝ → TorusForm0)
    (D : ℝ → TorusForm1) (B : ℝ → TorusForm2)
    (J : ℝ → TorusForm1) (Q : ℝ → TorusForm2) :
    IsSemiDiscreteMaxwellTorus E H D B J Q ↔
      IsSemiDiscreteMaxwell2D
        (fun t => torusToForm2D1 (E t)) (fun t => torusToForm2D0 (H t))
        (fun t => torusToForm2D1 (D t)) (fun t => torusToForm2D2 (B t))
        (fun t => torusToForm2D1 (J t)) (fun t => torusToForm2D2 (Q t)) := by
  constructor
  · intro h
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [torusToForm2D_dc1, h.faraday t]; rfl
    · rw [torusToForm2D_dc0, h.ampere t]; rfl
    · rw [torusToForm2D_dc1, h.gaussElectric t]
  · intro h
    refine ⟨fun t => torusToForm2D2_injective ?_, fun t => torusToForm2D1_injective ?_,
      fun t => torusToForm2D2_injective ?_⟩
    · rw [← torusToForm2D_dc1, h.faraday t]; rfl
    · rw [← torusToForm2D_dc0, h.ampere t]; rfl
    · rw [← torusToForm2D_dc1, h.gaussElectric t]

/-! ### Explicit Component Equations on $C(T)$ (Eqs. (4.11)–(4.15)) -/

private lemma dcTorus1_eq_iff (A : TorusForm1) (f : TorusIdx → ℝ) :
    dcTorus1 A = f ↔
      (A.c1 (1, 1) - A.c1 (1, 0) + A.c2 (0, 1) - A.c2 (1, 1) = f (1, 1) ∧
       A.c1 (0, 1) - A.c1 (0, 0) - A.c2 (0, 1) + A.c2 (1, 1) = f (0, 1) ∧
       A.c1 (1, 0) - A.c1 (1, 1) + A.c2 (0, 0) - A.c2 (1, 0) = f (1, 0) ∧
       A.c1 (0, 0) - A.c1 (0, 1) + A.c2 (1, 0) - A.c2 (0, 0) = f (0, 0)) := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have ht := congr_fun h (1, 1)
      simp [zmod2_one_add_one] at ht; linarith
    · have ht := congr_fun h (0, 1)
      simp [zmod2_one_add_one] at ht; linarith
    · have ht := congr_fun h (1, 0)
      simp [zmod2_one_add_one] at ht; linarith
    · have ht := congr_fun h (0, 0)
      simp at ht; linarith
  · rintro ⟨h11, h01, h10, h00⟩
    ext ⟨a, b⟩
    rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
      · simp [zmod2_one_add_one]; linarith

/-- Explicit four-equation component form of Faraday's law on $C(T)$
(Eq. (4.11), `Maxwell_arxiv.tex:795–800`). -/
theorem faraday_torus_iff_components (E : ℝ → TorusForm1) (B : ℝ → TorusForm2) :
    (∀ t, dcTorus1 (E t) = -dtTorus2 B t) ↔
      (∀ t,
        ((E t).c1 (1, 1) - (E t).c1 (1, 0) + (E t).c2 (0, 1) - (E t).c2 (1, 1) =
          -dtTorus2 B t (1, 1)) ∧
        ((E t).c1 (0, 1) - (E t).c1 (0, 0) - (E t).c2 (0, 1) + (E t).c2 (1, 1) =
          -dtTorus2 B t (0, 1)) ∧
        ((E t).c1 (1, 0) - (E t).c1 (1, 1) + (E t).c2 (0, 0) - (E t).c2 (1, 0) =
          -dtTorus2 B t (1, 0)) ∧
        ((E t).c1 (0, 0) - (E t).c1 (0, 1) + (E t).c2 (1, 0) - (E t).c2 (0, 0) =
          -dtTorus2 B t (0, 0))) :=
  forall_congr' fun t => dcTorus1_eq_iff (E t) (-dtTorus2 B t)

/-- Explicit four-equation component form of electric Gauss's law on $C(T)$
(Eq. (4.12), `Maxwell_arxiv.tex:802–807`). -/
theorem gauss_electric_torus_iff_components (D : ℝ → TorusForm1) (Q : ℝ → TorusForm2) :
    (∀ t, dcTorus1 (D t) = Q t) ↔
      (∀ t,
        ((D t).c1 (1, 1) - (D t).c1 (1, 0) + (D t).c2 (0, 1) - (D t).c2 (1, 1) = Q t (1, 1)) ∧
        ((D t).c1 (0, 1) - (D t).c1 (0, 0) - (D t).c2 (0, 1) + (D t).c2 (1, 1) = Q t (0, 1)) ∧
        ((D t).c1 (1, 0) - (D t).c1 (1, 1) + (D t).c2 (0, 0) - (D t).c2 (1, 0) = Q t (1, 0)) ∧
        ((D t).c1 (0, 0) - (D t).c1 (0, 1) + (D t).c2 (1, 0) - (D t).c2 (0, 0) = Q t (0, 0))) :=
  forall_congr' fun t => dcTorus1_eq_iff (D t) (Q t)

/-- Explicit eight-equation component form of Ampère's law on $C(T)$
(Eq. (4.13), `Maxwell_arxiv.tex:809–818`). -/
theorem ampere_torus_iff_components (H : ℝ → TorusForm0) (D J : ℝ → TorusForm1) :
    (∀ t, dcTorus0 (H t) = dtTorus1 D t + J t) ↔
      (∀ t,
        (H t (0, 1) - H t (1, 1) = (dtTorus1 D t).c1 (1, 1) + (J t).c1 (1, 1)) ∧
        (H t (1, 1) - H t (0, 1) = (dtTorus1 D t).c1 (0, 1) + (J t).c1 (0, 1)) ∧
        (H t (1, 1) - H t (1, 0) = (dtTorus1 D t).c2 (1, 0) + (J t).c2 (1, 0)) ∧
        (H t (1, 0) - H t (1, 1) = (dtTorus1 D t).c2 (1, 1) + (J t).c2 (1, 1)) ∧
        (H t (0, 0) - H t (1, 0) = (dtTorus1 D t).c1 (1, 0) + (J t).c1 (1, 0)) ∧
        (H t (1, 0) - H t (0, 0) = (dtTorus1 D t).c1 (0, 0) + (J t).c1 (0, 0)) ∧
        (H t (0, 1) - H t (0, 0) = (dtTorus1 D t).c2 (0, 0) + (J t).c2 (0, 0)) ∧
        (H t (0, 0) - H t (0, 1) = (dtTorus1 D t).c2 (0, 1) + (J t).c2 (0, 1))) := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  refine forall_congr' fun t => ⟨fun ht => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [zmod2_one_add_one] using
        congr_fun (congr_arg TorusForm1.c1 ht) (1, 1)
    · simpa using congr_fun (congr_arg TorusForm1.c1 ht) (0, 1)
    · simpa using congr_fun (congr_arg TorusForm1.c2 ht) (1, 0)
    · simpa [zmod2_one_add_one] using
        congr_fun (congr_arg TorusForm1.c2 ht) (1, 1)
    · simpa [zmod2_one_add_one] using
        congr_fun (congr_arg TorusForm1.c1 ht) (1, 0)
    · simpa using congr_fun (congr_arg TorusForm1.c1 ht) (0, 0)
    · simpa using congr_fun (congr_arg TorusForm1.c2 ht) (0, 0)
    · simpa [zmod2_one_add_one] using
        congr_fun (congr_arg TorusForm1.c2 ht) (0, 1)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    ext ⟨a, b⟩
    · rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
        simp [zmod2_one_add_one, h1, h2, h5, h6]
    · rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
        simp [zmod2_one_add_one, h3, h4, h7, h8]

/-- Explicit eight-equation component form of the electric constitutive law
$D = \varepsilon_0 \ast E$ on $C(T)$ (Eq. (4.14), `Maxwell_arxiv.tex:821–825`). -/
theorem constitutive_D_torus_iff (D E : TorusForm1) (ε₀ : ℝ) :
    D = ε₀ • starTorus1 E ↔
      (D.c1 (1, 1) = -ε₀ * E.c2 (1, 0) ∧
       D.c1 (0, 1) = -ε₀ * E.c2 (0, 0) ∧
       D.c1 (1, 0) = -ε₀ * E.c2 (1, 1) ∧
       D.c1 (0, 0) = -ε₀ * E.c2 (0, 1) ∧
       D.c2 (1, 1) = ε₀ * E.c1 (0, 1) ∧
       D.c2 (0, 1) = ε₀ * E.c1 (1, 1) ∧
       D.c2 (1, 0) = ε₀ * E.c1 (0, 0) ∧
       D.c2 (0, 0) = ε₀ * E.c1 (1, 0)) := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  constructor
  · rintro rfl
    simp [zmod2_one_add_one]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    ext ⟨a, b⟩
    · rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
        simp [zmod2_one_add_one, h1, h2, h3, h4]
    · rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
        simp [zmod2_one_add_one, h5, h6, h7, h8]

/-- Explicit four-equation component form of the magnetic constitutive law
$B = \mu_0 \ast H$ on $C(T)$ (Eq. (4.15), `Maxwell_arxiv.tex:827–829`). -/
theorem constitutive_B_torus_iff (B : TorusForm2) (H : TorusForm0) (μ₀ : ℝ) :
    B = μ₀ • starTorus0 H ↔
      (B (1, 1) = μ₀ * H (1, 1) ∧
       B (0, 1) = μ₀ * H (0, 1) ∧
       B (1, 0) = μ₀ * H (1, 0) ∧
       B (0, 0) = μ₀ * H (0, 0)) := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  constructor
  · rintro rfl
    simp
  · rintro ⟨h11, h01, h10, h00⟩
    ext ⟨a, b⟩
    rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
      simp [h11, h01, h10, h00]

/-! ### Reduced Row Echelon Form of $\mathcal{M}_1$ and Complex Eigenvectors of $\mathcal{M}_2$ -/

/-- Explicit reduced row echelon form of the Gauss constraint matrix $\mathcal{M}_1$
(`Maxwell_arxiv.tex:902–907`). -/
@[expose] def matM1Rref : Matrix (Fin 4) (Fin 8) ℝ :=
  ![![1, -1, 0, 0, 0, 0, 1, -1],
    ![0, 0, 1, -1, 0, 0, 1, -1],
    ![0, 0, 0, 0, 1, -1, -1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- Invertible $4 \times 4$ row-reduction matrix transforming `matM1` into `matM1Rref`. -/
@[expose] def matM1RowOp : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 1, 1],
    ![0, 0, 1, 1],
    ![0, 0, 0, -1],
    ![1, 1, 1, 1]]

/-- Explicit inverse of `matM1RowOp`. -/
@[expose] def matM1RowOpInv : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, -1, 0, 0],
    ![-1, 0, 0, 1],
    ![0, 1, 1, 0],
    ![0, 0, -1, 0]]

theorem matM1RowOp_mul_inv : matM1RowOp * matM1RowOpInv = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [matM1RowOp, matM1RowOpInv, Fin.sum_univ_succ]

theorem matM1RowOpInv_mul : matM1RowOpInv * matM1RowOp = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [matM1RowOp, matM1RowOpInv, Fin.sum_univ_succ]

/-- Row-reduction identity `matM1RowOp * matM1 = matM1Rref`. -/
theorem matM1RowOp_mul_matM1 : matM1RowOp * matM1 = matM1Rref := by
  ext i j
  rw [Matrix.mul_apply, matM1_eq]
  fin_cases i <;> fin_cases j <;> simp [matM1RowOp, matM1Rref, Fin.sum_univ_succ]

private lemma map_real_mulVec_complex (A : Matrix (Fin 9) (Fin 9) ℝ) (x : Fin 9 → ℝ) :
    (A.map (algebraMap ℝ ℂ)).mulVec (fun i => (x i : ℂ)) =
      fun i => ((A.mulVec x i : ℝ) : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma matM2_complex_vecH8 :
    (matM2.map (algebraMap ℝ ℂ)).mulVec (fun i => (vecH8 i : ℂ)) =
      (2 * Real.sqrt 2 : ℂ) • (fun i => (vecH9 i : ℂ)) := by
  rw [map_real_mulVec_complex, matM2_mulVec_vecH8]
  ext i
  simp

private lemma matM2_complex_vecH9 :
    (matM2.map (algebraMap ℝ ℂ)).mulVec (fun i => (vecH9 i : ℂ)) =
      (-(2 * Real.sqrt 2 : ℂ)) • (fun i => (vecH8 i : ℂ)) := by
  rw [map_real_mulVec_complex, matM2_mulVec_vecH9]
  ext i
  simp

/-- Complex eigenvector relation for $\mathcal{M}_2$ at eigenvalue $\lambda = 2\sqrt{2}i$
with eigenvector $\mathbf{h}_8 - i\mathbf{h}_9$ (`Maxwell_arxiv.tex:963–967`). -/
theorem matM2_complex_eigenvector_pos :
    (matM2.map (algebraMap ℝ ℂ)).mulVec (fun i => (vecH8 i : ℂ) - Complex.I * (vecH9 i : ℂ)) =
      ((2 * Real.sqrt 2 : ℂ) * Complex.I) •
        (fun i => (vecH8 i : ℂ) - Complex.I * (vecH9 i : ℂ)) := by
  let u8 : Fin 9 → ℂ := fun i => (vecH8 i : ℂ)
  let u9 : Fin 9 → ℂ := fun i => (vecH9 i : ℂ)
  have hv : (fun i => (vecH8 i : ℂ) - Complex.I * (vecH9 i : ℂ)) = u8 - Complex.I • u9 := rfl
  rw [hv, Matrix.mulVec_sub, Matrix.mulVec_smul, matM2_complex_vecH8, matM2_complex_vecH9]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc (2 * Real.sqrt 2 : ℂ) * u9 i - Complex.I * (-(2 * Real.sqrt 2 : ℂ) * u8 i)
      = (2 * Real.sqrt 2 : ℂ) * Complex.I * u8 i -
          (2 * Real.sqrt 2 : ℂ) * (-1 : ℂ) * u9 i := by ring
    _ = (2 * Real.sqrt 2 : ℂ) * Complex.I * u8 i -
          (2 * Real.sqrt 2 : ℂ) * (Complex.I * Complex.I) * u9 i := by rw [Complex.I_mul_I]
    _ = ((2 * Real.sqrt 2 : ℂ) * Complex.I) * (u8 i - Complex.I * u9 i) := by ring

/-- Conjugate complex eigenvector relation for $\mathcal{M}_2$ at eigenvalue
$\lambda = -2\sqrt{2}i$ with eigenvector $\mathbf{h}_8 + i\mathbf{h}_9$
(`Maxwell_arxiv.tex:963–967`). -/
theorem matM2_complex_eigenvector_neg :
    (matM2.map (algebraMap ℝ ℂ)).mulVec (fun i => (vecH8 i : ℂ) + Complex.I * (vecH9 i : ℂ)) =
      (-((2 * Real.sqrt 2 : ℂ) * Complex.I)) •
        (fun i => (vecH8 i : ℂ) + Complex.I * (vecH9 i : ℂ)) := by
  let u8 : Fin 9 → ℂ := fun i => (vecH8 i : ℂ)
  let u9 : Fin 9 → ℂ := fun i => (vecH9 i : ℂ)
  have hv : (fun i => (vecH8 i : ℂ) + Complex.I * (vecH9 i : ℂ)) = u8 + Complex.I • u9 := rfl
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, matM2_complex_vecH8, matM2_complex_vecH9]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (2 * Real.sqrt 2 : ℂ) * u9 i + Complex.I * (-(2 * Real.sqrt 2 : ℂ) * u8 i)
      = -(2 * Real.sqrt 2 : ℂ) * Complex.I * u8 i -
          (2 * Real.sqrt 2 : ℂ) * (-1 : ℂ) * u9 i := by ring
    _ = -(2 * Real.sqrt 2 : ℂ) * Complex.I * u8 i -
          (2 * Real.sqrt 2 : ℂ) * (Complex.I * Complex.I) * u9 i := by rw [Complex.I_mul_I]
    _ = (-((2 * Real.sqrt 2 : ℂ) * Complex.I)) * (u8 i + Complex.I * u9 i) := by ring

/-! ### Complete Torus Maxwell General Solution Theorems (`Maxwell_arxiv.tex:976`) -/

/-- Pointwise differentiability in time of a discrete $0$-form on $C(T)$. -/
@[expose] def DifferentiableTorus0 (H : ℝ → TorusForm0) : Prop :=
  ∀ p, Differentiable ℝ (fun t => H t p)

/-- Pointwise differentiability in time of a discrete $1$-form on $C(T)$. -/
@[expose] def DifferentiableTorus1 (E : ℝ → TorusForm1) : Prop :=
  (∀ p, Differentiable ℝ (fun t => (E t).c1 p)) ∧
    (∀ p, Differentiable ℝ (fun t => (E t).c2 p))

/-- Smoothness (differentiability in $t$) of every coordinate of `torusGeneralSolution9 c`. -/
theorem torusGeneralSolution9_differentiable (c : Fin 9 → ℝ) (i : Fin 9) :
    Differentiable ℝ (fun t => torusGeneralSolution9 c t i) := by
  let ω := 2 * Real.sqrt 2
  have hem2 : Differentiable ℝ (fun t : ℝ => Real.exp (-2 * t)) :=
    Real.differentiable_exp.comp (differentiable_id.const_mul (-2 : ℝ))
  have hep2 : Differentiable ℝ (fun t : ℝ => Real.exp (2 * t)) :=
    Real.differentiable_exp.comp (differentiable_id.const_mul (2 : ℝ))
  have hcos : Differentiable ℝ (fun t : ℝ => Real.cos (ω * t)) :=
    Real.differentiable_cos.comp (differentiable_id.const_mul ω)
  have hsin : Differentiable ℝ (fun t : ℝ => Real.sin (ω * t)) :=
    Real.differentiable_sin.comp (differentiable_id.const_mul ω)
  have hfn : (fun t => torusGeneralSolution9 c t i) = fun t =>
      c 0 * vecH1 i + c 1 * vecH2 i + c 2 * vecH3 i +
      (c 3 * Real.exp (-2 * t)) * vecH4 i + (c 4 * Real.exp (-2 * t)) * vecH5 i +
      (c 5 * Real.exp (2 * t)) * vecH6 i + (c 6 * Real.exp (2 * t)) * vecH7 i +
      (c 7 * Real.cos (ω * t) - c 8 * Real.sin (ω * t)) * vecH8 i +
      (c 7 * Real.sin (ω * t) + c 8 * Real.cos (ω * t)) * vecH9 i := by
    ext t; exact torusGeneralSolution9_apply c t i
  rw [hfn]
  exact (((((((((differentiable_const _).add (differentiable_const _)).add
    (differentiable_const _)).add ((hem2.const_mul _).mul_const _)).add
    ((hem2.const_mul _).mul_const _)).add ((hep2.const_mul _).mul_const _)).add
    ((hep2.const_mul _).mul_const _)).add
    (((hcos.const_mul _).sub (hsin.const_mul _)).mul_const _)).add
    (((hsin.const_mul _).add (hcos.const_mul _)).mul_const _))

private lemma lift9To12_differentiable {y : ℝ → Fin 9 → ℝ}
    (hy : ∀ j, Differentiable ℝ (fun t => y t j)) (i : Fin 12) :
    Differentiable ℝ (fun t => lift9To12 (y t) i) := by
  simp_rw [lift9To12_apply]
  fin_cases i <;>
    first
    | exact ((hy _).sub (hy _)).add (hy _)
    | exact ((hy _).add (hy _)).sub (hy _)
    | exact hy _

private lemma deriv_lift9To12 {y : ℝ → Fin 9 → ℝ}
    (hy : ∀ j, Differentiable ℝ (fun t => y t j)) (t : ℝ) (i : Fin 12) :
    deriv (fun s => lift9To12 (y s) i) t =
      lift9To12 (fun j => deriv (fun s => y s j) t) i := by
  simp_rw [lift9To12_apply]
  fin_cases i
  · exact (deriv_fun_add ((hy 0 t).sub (hy 3 t)) (hy 4 t)).trans
      (congrArg (· + deriv (fun s => y s 4) t) (deriv_fun_sub (hy 0 t) (hy 3 t)))
  · rfl
  · exact (deriv_fun_add ((hy 1 t).sub (hy 3 t)) (hy 4 t)).trans
      (congrArg (· + deriv (fun s => y s 4) t) (deriv_fun_sub (hy 1 t) (hy 3 t)))
  · rfl
  · exact (deriv_fun_sub ((hy 2 t).add (hy 3 t)) (hy 4 t)).trans
      (congrArg (· - deriv (fun s => y s 4) t) (deriv_fun_add (hy 2 t) (hy 3 t)))
  all_goals rfl

/-- The lifted $12$-component analytical trajectory `torusGeneralSolution12 c` is
differentiable and satisfies both $\frac{d}{dt}[EH]^\top = \mathcal{M}[EH]^\top$
(Eq. (4.18), `Maxwell_arxiv.tex:865–867`) and the Gauss constraint $\mathcal{M}_1[EH]^\top = 0$
(Eq. (4.19), `Maxwell_arxiv.tex:869–871`). -/
theorem torusGeneralSolution12_solves_ode (c : Fin 9 → ℝ) :
    (∀ i, Differentiable ℝ (fun t => torusGeneralSolution12 c t i)) ∧
    (∀ t i, deriv (fun s => torusGeneralSolution12 c s i) t =
      (matM.mulVec (torusGeneralSolution12 c t)) i) ∧
    (∀ t, matM1Ext.mulVec (torusGeneralSolution12 c t) = 0) := by
  have hdiff9 := torusGeneralSolution9_differentiable c
  refine ⟨fun i => lift9To12_differentiable hdiff9 i, fun t i => ?_, fun t => ?_⟩
  · rw [torusGeneralSolution12_apply]
    simp_rw [torusGeneralSolution12_apply]
    rw [deriv_lift9To12 hdiff9 t i]
    have hode9 : (fun j => deriv (fun s => torusGeneralSolution9 c s j) t) =
        matM2.mulVec (torusGeneralSolution9 c t) := by
      ext j
      exact torusGeneralSolution9_solves_ode c t j
    rw [hode9, ← matM_mulVec_lift9To12]
  · exact (ker_matM1Ext_iff (torusGeneralSolution12 c t)).mpr ⟨torusGeneralSolution9 c t, rfl⟩

/-- Unpacking `torusGeneralSolution12 c` yields a smooth solution $(E, H, D, B)$ of the
charge-free natural-unit semi-discrete Maxwell system on $C(T)$. -/
theorem torusGeneralSolution12_solves_maxwell (c : Fin 9 → ℝ) :
    let E : ℝ → TorusForm1 := fun t => (unpackEH (torusGeneralSolution12 c t)).1
    let H : ℝ → TorusForm0 := fun t => (unpackEH (torusGeneralSolution12 c t)).2
    let D : ℝ → TorusForm1 := fun t => starTorus1 (E t)
    let B : ℝ → TorusForm2 := fun t => starTorus0 (H t)
    IsSemiDiscreteMaxwellTorus E H D B 0 0 ∧ DifferentiableTorus1 E ∧ DifferentiableTorus0 H := by
  intro E H D B
  have hsol := torusGeneralSolution12_solves_ode c
  have hpack : ∀ s, packEH (E s) (H s) = torusGeneralSolution12 c s :=
    fun s => packEH_unpackEH (torusGeneralSolution12 c s)
  refine ⟨?_, ⟨fun p => ?_, fun p => ?_⟩, fun p => ?_⟩
  · refine (maxwellTorus_iff_matrix_ode (fun _ => rfl) (fun _ => rfl)).mpr
      ⟨fun t i => ?_, fun t => ?_⟩
    · simpa only [hpack] using hsol.2.1 t i
    · simpa only [hpack] using hsol.2.2 t
  · rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> exact hsol.1 _
  · rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> exact hsol.1 _
  · rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> exact hsol.1 _

/-- Completeness and uniqueness of the nine-parameter general analytical solution on the
combinatorial torus (`Maxwell_arxiv.tex:976`): every smooth charge-free natural-unit solution
$(E, H, D, B)$ of `IsSemiDiscreteMaxwellTorus` arises from a unique $c \in \mathbb{R}^9$. -/
theorem maxwellTorus_general_solution_complete
    (E D : ℝ → TorusForm1) (H : ℝ → TorusForm0) (B : ℝ → TorusForm2)
    (hmax : IsSemiDiscreteMaxwellTorus E H D B 0 0)
    (hD : ∀ t, D t = starTorus1 (E t))
    (hB : ∀ t, B t = starTorus0 (H t))
    (hE : DifferentiableTorus1 E)
    (hH : DifferentiableTorus0 H) :
    ∃! c : Fin 9 → ℝ, ∀ t, (E t, H t) = unpackEH (torusGeneralSolution12 c t) := by
  obtain ⟨hode12, halg12⟩ := (maxwellTorus_iff_matrix_ode hD hB).mp hmax
  let x : ℝ → Fin 12 → ℝ := fun t => packEH (E t) (H t)
  have hdiff12 : ∀ i : Fin 12, Differentiable ℝ (fun t => x t i) := by
    intro i
    fin_cases i <;> simp only [x, packEH_eq] <;>
      first | exact hE.1 _ | exact hE.2 _ | exact hH _
  let y : ℝ → Fin 9 → ℝ := fun t =>
    ![x t 1, x t 3, x t 5, x t 6, x t 7, x t 8, x t 9, x t 10, x t 11]
  have hxy : ∀ t, x t = lift9To12 (y t) := by
    intro t
    have h0 := congr_fun (halg12 t) 0
    have h1 := congr_fun (halg12 t) 1
    have h2 := congr_fun (halg12 t) 2
    have h3 := congr_fun (halg12 t) 3
    rw [matM1Ext_eq] at h0 h1 h2 h3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    ext i
    rw [lift9To12_apply]
    fin_cases i <;> simp [y] <;> linarith
  let idx : Fin 9 → Fin 12 := ![1, 3, 5, 6, 7, 8, 9, 10, 11]
  have hy_idx : ∀ s j, y s j = x s (idx j) := by
    intro s j
    fin_cases j <;> rfl
  have hdiff9 : ∀ j : Fin 9, Differentiable ℝ (fun t => y t j) := by
    intro j
    simpa only [hy_idx] using hdiff12 (idx j)
  have hode9 : ∀ t (j : Fin 9), deriv (fun s => y s j) t = (matM2.mulVec (y t)) j := by
    intro t j
    calc deriv (fun s => y s j) t
        = deriv (fun s => x s (idx j)) t := by
            congr 1; ext s; exact hy_idx s j
      _ = (matM.mulVec (x t)) (idx j) := hode12 t (idx j)
      _ = (matM.mulVec (lift9To12 (y t))) (idx j) := by rw [hxy t]
      _ = lift9To12 (matM2.mulVec (y t)) (idx j) := by rw [matM_mulVec_lift9To12]
      _ = (matM2.mulVec (y t)) j := by fin_cases j <;> rfl
  obtain ⟨c, hc, hc_uniq⟩ := torusGeneralSolution9_complete (fun j t => hdiff9 j t) hode9
  refine ⟨c, fun t => ?_, fun c' hc' => hc_uniq c' fun t => ?_⟩
  · have hxt : x t = torusGeneralSolution12 c t := by
      rw [hxy t, hc t]
      rfl
    have hunp := congr_arg unpackEH hxt
    simpa [x, unpackEH_packEH] using hunp
  · have hxt' : x t = torusGeneralSolution12 c' t := by
      have hp := congr_arg (fun p => packEH p.1 p.2) (hc' t)
      simpa [x, packEH_unpackEH] using hp
    ext j
    rw [hy_idx t j, hxt']
    change lift9To12 (torusGeneralSolution9 c' t) (idx j) = torusGeneralSolution9 c' t j
    fin_cases j <;> rfl

/-- Non-vacuity witness: an explicit non-zero time-varying solution $(E, H, D, B)$ of the
charge-free natural-unit semi-discrete Maxwell system on $C(T)$ (arising from the exponential
mode $c = e_6$, i.e. $e^{2t} \mathbf{h}_6$). -/
theorem maxwellTorus_nonvacuous :
    ∃ (E D : ℝ → TorusForm1) (H : ℝ → TorusForm0) (B : ℝ → TorusForm2),
      IsSemiDiscreteMaxwellTorus E H D B 0 0 ∧
      (∀ t, D t = starTorus1 (E t)) ∧
      (∀ t, B t = starTorus0 (H t)) ∧
      DifferentiableTorus1 E ∧
      DifferentiableTorus0 H ∧
      H 0 ≠ 0 ∧ E 1 ≠ 0 ∧ H 1 ≠ H 0 := by
  let c : Fin 9 → ℝ := Pi.single 5 1
  let E : ℝ → TorusForm1 := fun t => (unpackEH (torusGeneralSolution12 c t)).1
  let H : ℝ → TorusForm0 := fun t => (unpackEH (torusGeneralSolution12 c t)).2
  let D : ℝ → TorusForm1 := fun t => starTorus1 (E t)
  let B : ℝ → TorusForm2 := fun t => starTorus0 (H t)
  obtain ⟨hmax, hE, hH⟩ := torusGeneralSolution12_solves_maxwell c
  refine ⟨E, D, H, B, hmax, fun _ => rfl, fun _ => rfl, hE, hH, ?_, ?_, ?_⟩
  · intro h0
    have h10 := congr_fun h0 (1, 0)
    dsimp only [H] at h10
    rw [unpackEH_snd, torusGeneralSolution12_apply, lift9To12_apply] at h10
    simp [torusGeneralSolution9_apply, c, vecH6_eq] at h10
  · intro hE1
    have h01 := congr_fun (congr_arg TorusForm1.c1 hE1) (0, 1)
    dsimp only [E] at h01
    rw [unpackEH_fst_c1, torusGeneralSolution12_apply, lift9To12_apply] at h01
    simp [torusGeneralSolution9_apply, c, vecH6_eq] at h01
  · intro h10eq
    have h10 := congr_fun h10eq (1, 0)
    dsimp only [H] at h10
    simp only [unpackEH_snd, torusGeneralSolution12_apply, lift9To12_apply] at h10
    simp [torusGeneralSolution9_apply, c, vecH6_eq] at h10

attribute [nolint defsWithUnderscore] matM1Rref matM1RowOp matM1RowOpInv
  DifferentiableTorus0 DifferentiableTorus1

end Papers.arxiv_2510_26427
