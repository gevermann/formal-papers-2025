module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import Papers.arxiv_2512_06359.ConicReformulation

/-!
# Inequality Slack Reformulations and Equivalence of Extended Polyhedral-SDPs

This module formalizes Section 2.1 (`\label{subsec-ineq}`, `\eqref{eq-ieq-slack}`) of Di Hou,
Tianyun Tang, and Kim-Chuan Toh, *A Low-rank Augmented
Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization*
(`arXiv:2512.06359v1`), inside `Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Symmetric congruence transport**: `symmFrobeniusCongr`,
  `symmFrobeniusCongr_mem_psdCone_iff`, `symmFrobeniusCongr_normMatrix`,
  `symmFrobeniusCongr_consistencySubspace_iff`, and `polySdpOptVal_congr`.
- **Inequality-to-equality POP reformulations**:
  `ineqPopFeasibleSet`, `ineqPopOptVal`, `stdSlackPopOptVal_eq_ineqPopOptVal`,
  `sqSlackPopOptVal_eq_ineqPopOptVal`, and `stdSlackPopOptVal_eq_sqSlackPopOptVal`.
- **Extended monomial bases $\mathcal{A}_1, \mathcal{A}_2$ and relaxation equivalence**:
  `stdSlackExpSet`, `sqSlackExpSet`, `slackExpEquiv`, `slackExpEquiv_add_eq_iff`,
  `slackSymmEquiv`, `stdSlackConstraintMat`, `sqSlackConstraintMat`,
  `inner_stdSlackConstraintMat_liftedMonomialMatrix`,
  `inner_sqSlackConstraintMat_liftedMonomialMatrix`, `polySdpOptVal_stdSlack_eq_sqSlack`, and
  `polySdpOptVal_stdSlack_eq_sqSlack_constraints`.
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix

/-! ### Symmetric Frobenius Congruence Helpers -/

/-- Isometric linear equivalence on symmetric matrices induced by an index bijection
`e : ι ≃ κ`. -/
noncomputable def symmFrobeniusCongr {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    Matrix.SymmFrobenius ι ≃ₗᵢ[ℝ] Matrix.SymmFrobenius κ where
  toFun X := Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e.symm e.symm)
    (X.isSymm_toMatrix.submatrix e.symm)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun Y := Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix e e)
    (Y.isSymm_toMatrix.submatrix e)
  left_inv X := by ext; simp
  right_inv Y := by ext; simp
  norm_map' X := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.submatrix_apply]
    congr 1; exact (Equiv.sum_comp e.symm _).trans
      (Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e.symm fun j ↦ X.toMatrix i j ^ 2)

/-- Entrywise formula for `symmFrobeniusCongr e`. -/
@[simp] theorem toMatrix_symmFrobeniusCongr_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (X : Matrix.SymmFrobenius ι) (i j : κ) :
    (symmFrobeniusCongr e X).toMatrix i j = X.toMatrix (e.symm i) (e.symm j) := by
  simp [symmFrobeniusCongr]

/-- Entrywise formula for the inverse `(symmFrobeniusCongr e).symm`. -/
@[simp] theorem toMatrix_symmFrobeniusCongr_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (Y : Matrix.SymmFrobenius κ) (i j : ι) :
    ((symmFrobeniusCongr e).symm Y).toMatrix i j = Y.toMatrix (e i) (e j) := by
  have h := toMatrix_symmFrobeniusCongr_apply e ((symmFrobeniusCongr e).symm Y) (e i) (e j)
  rw [(symmFrobeniusCongr e).apply_symm_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at h
  exact h.symm

/-- `symmFrobeniusCongr e` preserves the PSD cone. -/
theorem symmFrobeniusCongr_mem_psdCone_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (X : Matrix.SymmFrobenius ι) :
    symmFrobeniusCongr e X ∈ ProperCone.psdCone κ ↔ X ∈ ProperCone.psdCone ι := by
  rw [ProperCone.mem_psdCone_iff, ProperCone.mem_psdCone_iff]
  have hsub : (symmFrobeniusCongr e X).toMatrix = X.toMatrix.submatrix e.symm e.symm :=
    Matrix.ext fun i j ↦ toMatrix_symmFrobeniusCongr_apply e X i j
  rw [hsub]; exact ⟨fun h ↦ by simpa using h.submatrix e, fun h ↦ h.submatrix e.symm⟩

/-- `symmFrobeniusCongr e` maps `normMatrix` to `normMatrix` whenever `e` matches `leadExp`. -/
theorem symmFrobeniusCongr_normMatrix {n₁ τ₁ n₂ τ₂ : ℕ}
    {𝒜₁ : Finset (HomogExp n₁ τ₁)} {he₁ : leadExp n₁ τ₁ ∈ 𝒜₁}
    {𝒜₂ : Finset (HomogExp n₂ τ₂)} {he₂ : leadExp n₂ τ₂ ∈ 𝒜₂}
    (e : 𝒜₁ ≃ 𝒜₂) (hlead : e ⟨leadExp n₁ τ₁, he₁⟩ = ⟨leadExp n₂ τ₂, he₂⟩) :
    symmFrobeniusCongr e (normMatrix 𝒜₁ he₁) = normMatrix 𝒜₂ he₂ := by
  classical
  ext u v; rw [toMatrix_symmFrobeniusCongr_apply, normMatrix_def, normMatrix_def,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  simp only [Equiv.symm_apply_eq, hlead]

/-- `symmFrobeniusCongr e` preserves `consistencySubspace` when `e` preserves pairwise exponent
sums. -/
theorem symmFrobeniusCongr_consistencySubspace_iff {n₁ τ₁ n₂ τ₂ : ℕ}
    {𝒜₁ : Finset (HomogExp n₁ τ₁)} {𝒜₂ : Finset (HomogExp n₂ τ₂)} (e : 𝒜₁ ≃ 𝒜₂)
    (hadd : ∀ u v u' v' : 𝒜₁,
      (e u).1.1 + (e v).1.1 = (e u').1.1 + (e v').1.1 ↔ u.1.1 + v.1.1 = u'.1.1 + v'.1.1)
    (X : Matrix.SymmFrobenius 𝒜₁) :
    symmFrobeniusCongr e X ∈ consistencySubspace 𝒜₂ ↔ X ∈ consistencySubspace 𝒜₁ := by
  rw [mem_consistencySubspace_iff, mem_consistencySubspace_iff]
  refine ⟨fun h u v u' v' heq ↦ ?_, fun h u v u' v' heq ↦ ?_⟩
  · simpa only [toMatrix_symmFrobeniusCongr_apply, Equiv.symm_apply_apply] using
      h (e u) (e v) (e u') (e v') ((hadd u v u' v').mpr heq)
  · rw [toMatrix_symmFrobeniusCongr_apply, toMatrix_symmFrobeniusCongr_apply]
    exact h _ _ _ _ ((hadd _ _ _ _).mp (by simpa using heq))

/-- Transporting `polySdpOptVal` along an isometric congruence `symmFrobeniusCongr e` preserves
the optimal value. -/
theorem polySdpOptVal_congr {n₁ τ₁ n₂ τ₂ m₁ m₂ l : ℕ}
    {𝒜₁ : Finset (HomogExp n₁ τ₁)} {he₁ : leadExp n₁ τ₁ ∈ 𝒜₁}
    {𝒜₂ : Finset (HomogExp n₂ τ₂)} {he₂ : leadExp n₂ τ₂ ∈ 𝒜₂} (e : 𝒜₁ ≃ 𝒜₂)
    (hnorm : symmFrobeniusCongr e (normMatrix 𝒜₁ he₁) = normMatrix 𝒜₂ he₂)
    (hcons : ∀ X, symmFrobeniusCongr e X ∈ consistencySubspace 𝒜₂ ↔ X ∈ consistencySubspace 𝒜₁)
    {P₁ : Set (Matrix.SymmFrobenius 𝒜₁)} {P₂ : Set (Matrix.SymmFrobenius 𝒜₂)}
    (hP : ∀ X, symmFrobeniusCongr e X ∈ P₂ ↔ X ∈ P₁)
    {A₁ : Matrix (Fin m₁) 𝒜₁ ℝ} {A₂ : Matrix (Fin m₂) 𝒜₂ ℝ}
    (hA : ∀ X, A₂ * (symmFrobeniusCongr e X).toMatrix = 0 ↔ A₁ * X.toMatrix = 0)
    (Q0 : Matrix.SymmFrobenius 𝒜₁) (Q : Fin l → Matrix.SymmFrobenius 𝒜₁) :
    polySdpOptVal 𝒜₁ he₁ P₁ A₁ Q0 Q = polySdpOptVal 𝒜₂ he₂ P₂ A₂
      (symmFrobeniusCongr e Q0) (fun i ↦ symmFrobeniusCongr e (Q i)) := by
  let S := symmFrobeniusCongr e
  have hmem : ∀ X, S X ∈ polySdpFeasibleSet 𝒜₂ he₂ P₂ A₂ (fun i ↦ S (Q i)) ↔
      X ∈ polySdpFeasibleSet 𝒜₁ he₁ P₁ A₁ Q := fun X ↦ by
    rw [mem_polySdpFeasibleSet_iff, mem_polySdpFeasibleSet_iff, ← hnorm, S.inner_map_map,
      hA X, symmFrobeniusCongr_mem_psdCone_iff, hP X, hcons X]; simp only [S.inner_map_map]
  rw [polySdpOptVal_def, polySdpOptVal_def, infObjVal_def, infObjVal_def]; congr 1; ext z
  refine ⟨fun ⟨X, hX, hz⟩ ↦ ⟨S X, (hmem X).mpr hX, by dsimp only at hz ⊢; rwa [S.inner_map_map]⟩,
    fun ⟨Y, hY, hz⟩ ↦ ⟨S.symm Y, (hmem _).mp (by rwa [S.apply_symm_apply]), ?_⟩⟩
  dsimp only at hz ⊢; rwa [← S.apply_symm_apply Y, S.inner_map_map] at hz

/-! ### Section 2.1: Inequality Reformulation via Slack and Squared-Slack Variables -/

/-- Feasible set $\{w \in D \mid f_i(w) \ge 0 \ \forall i\}$ of an inequality-constrained POP. -/
def ineqPopFeasibleSet {n m : ℕ} (D : Set (Fin n → ℝ))
    (f : Fin m → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {w ∈ D | ∀ i, 0 ≤ MvPolynomial.eval w (f i)}

@[simp] theorem mem_ineqPopFeasibleSet_iff {n m : ℕ} {D : Set (Fin n → ℝ)}
    {f : Fin m → MvPolynomial (Fin n) ℝ} {w : Fin n → ℝ} :
    w ∈ ineqPopFeasibleSet D f ↔ w ∈ D ∧ ∀ i, 0 ≤ MvPolynomial.eval w (f i) := Iff.rfl

/-- Optimal value of an inequality-constrained POP on `D` in `EReal`. -/
noncomputable def ineqPopOptVal {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  infObjVal (fun w ↦ MvPolynomial.eval w f₀) (ineqPopFeasibleSet D f)

theorem ineqPopOptVal_def {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    ineqPopOptVal D f₀ f =
      infObjVal (fun w ↦ MvPolynomial.eval w f₀) (ineqPopFeasibleSet D f) := by
  dsimp [ineqPopOptVal]

/-- Standard-slack conic domain $D \times \mathbb{R}_+^m \subseteq \mathbb{R}^{n+m}$. -/
def stdSlackDomain {n : ℕ} (m : ℕ) (D : Set (Fin n → ℝ)) : Set (Fin (n + m) → ℝ) :=
  {z | (fun i ↦ z (Fin.castAdd m i)) ∈ D ∧ ∀ k : Fin m, 0 ≤ z (Fin.natAdd n k)}

@[simp] theorem mem_stdSlackDomain_iff {n m : ℕ} {D : Set (Fin n → ℝ)} {z : Fin (n + m) → ℝ} :
    z ∈ stdSlackDomain m D ↔
      (fun i ↦ z (Fin.castAdd m i)) ∈ D ∧ ∀ k : Fin m, 0 ≤ z (Fin.natAdd n k) := Iff.rfl

/-- If `D` is a cone, then `stdSlackDomain m D` is a cone. -/
theorem isCone_stdSlackDomain {n m : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCone D) :
    IsCone (stdSlackDomain m D) :=
  isCone_iff.mpr fun c hc _ hz ↦ ⟨isCone_iff.mp hD c hc _ hz.1, fun k ↦ mul_nonneg hc (hz.2 k)⟩

/-- Squared-slack conic domain $D \times \mathbb{R}^m \subseteq \mathbb{R}^{n+m}$. -/
def sqSlackDomain {n : ℕ} (m : ℕ) (D : Set (Fin n → ℝ)) : Set (Fin (n + m) → ℝ) :=
  {z | (fun i ↦ z (Fin.castAdd m i)) ∈ D}

@[simp] theorem mem_sqSlackDomain_iff {n m : ℕ} {D : Set (Fin n → ℝ)} {z : Fin (n + m) → ℝ} :
    z ∈ sqSlackDomain m D ↔ (fun i ↦ z (Fin.castAdd m i)) ∈ D := Iff.rfl

/-- If `D` is a cone, then `sqSlackDomain m D` is a cone. -/
theorem isCone_sqSlackDomain {n m : ℕ} {D : Set (Fin n → ℝ)} (hD : IsCone D) :
    IsCone (sqSlackDomain m D) :=
  isCone_iff.mpr fun c hc _ hz ↦ isCone_iff.mp hD c hc _ hz

/-- Standard-slack equality polynomials $f_k(w) - u_k$ in `MvPolynomial (Fin (n + m)) ℝ`. -/
noncomputable def stdSlackConstraint {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) ℝ) :
    Fin m → MvPolynomial (Fin (n + m)) ℝ :=
  fun k ↦ MvPolynomial.rename (Fin.castAdd m) (f k) - MvPolynomial.X (Fin.natAdd n k)

@[simp] theorem eval_stdSlackConstraint {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) ℝ)
    (z : Fin (n + m) → ℝ) (k : Fin m) :
    MvPolynomial.eval z (stdSlackConstraint f k) =
      MvPolynomial.eval (fun i ↦ z (Fin.castAdd m i)) (f k) - z (Fin.natAdd n k) := by
  dsimp [stdSlackConstraint]; rw [map_sub, MvPolynomial.eval_rename, MvPolynomial.eval_X]; rfl

/-- Squared-slack equality polynomials $f_k(w) - v_k^2$ in `MvPolynomial (Fin (n + m)) ℝ`. -/
noncomputable def sqSlackConstraint {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) ℝ) :
    Fin m → MvPolynomial (Fin (n + m)) ℝ :=
  fun k ↦ MvPolynomial.rename (Fin.castAdd m) (f k) - MvPolynomial.X (Fin.natAdd n k) ^ 2

@[simp] theorem eval_sqSlackConstraint {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) ℝ)
    (z : Fin (n + m) → ℝ) (k : Fin m) :
    MvPolynomial.eval z (sqSlackConstraint f k) =
      MvPolynomial.eval (fun i ↦ z (Fin.castAdd m i)) (f k) - z (Fin.natAdd n k) ^ 2 := by
  dsimp [sqSlackConstraint]; rw [map_sub, MvPolynomial.eval_rename, map_pow, MvPolynomial.eval_X]
  rfl

/-- Optimal value of the standard-slack equality POP reformulation. -/
noncomputable def stdSlackPopOptVal {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  popOptVal (stdSlackDomain m D) (MvPolynomial.rename (Fin.castAdd m) f₀) (stdSlackConstraint f)

theorem stdSlackPopOptVal_def {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    stdSlackPopOptVal D f₀ f =
      popOptVal (stdSlackDomain m D) (MvPolynomial.rename (Fin.castAdd m) f₀)
        (stdSlackConstraint f) := by dsimp [stdSlackPopOptVal]

/-- Optimal value of the squared-slack equality POP reformulation. -/
noncomputable def sqSlackPopOptVal {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) : EReal :=
  popOptVal (sqSlackDomain m D) (MvPolynomial.rename (Fin.castAdd m) f₀) (sqSlackConstraint f)

theorem sqSlackPopOptVal_def {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    sqSlackPopOptVal D f₀ f =
      popOptVal (sqSlackDomain m D) (MvPolynomial.rename (Fin.castAdd m) f₀)
        (sqSlackConstraint f) := by dsimp [sqSlackPopOptVal]

private theorem slackPopOptVal_aux {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ)
    {D' : Set (Fin (n + m) → ℝ)} {g : Fin m → MvPolynomial (Fin (n + m)) ℝ}
    (h1 : ∀ z ∈ popFeasibleSet D' g, (fun i ↦ z (Fin.castAdd m i)) ∈ ineqPopFeasibleSet D f)
    (h2 : ∀ w ∈ ineqPopFeasibleSet D f, ∃ y : Fin m → ℝ, Fin.addCases w y ∈ popFeasibleSet D' g) :
    popOptVal D' (MvPolynomial.rename (Fin.castAdd m) f₀) g = ineqPopOptVal D f₀ f := by
  rw [popOptVal_def, ineqPopOptVal_def, infObjVal_def, infObjVal_def]; congr 1; ext v
  refine ⟨fun ⟨z, hz, hv⟩ ↦
      ⟨_, h1 z hz, by dsimp only at hv ⊢; rwa [MvPolynomial.eval_rename] at hv⟩,
    fun ⟨w, hw, hv⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := h2 w hw
  have hzl : (fun i ↦ Fin.addCases w y i) ∘ Fin.castAdd m = w := by ext i; simp
  exact ⟨Fin.addCases w y, hy, by dsimp only at hv ⊢; rwa [MvPolynomial.eval_rename, hzl]⟩

/-- Standard-slack equality POP optimal value equals the inequality POP optimal value. -/
theorem stdSlackPopOptVal_eq_ineqPopOptVal {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    stdSlackPopOptVal D f₀ f = ineqPopOptVal D f₀ f :=
  slackPopOptVal_aux D f₀ f
    (fun z hz ↦ by
      rw [mem_popFeasibleSet_iff, mem_stdSlackDomain_iff] at hz
      exact ⟨hz.1.1, fun k ↦ by
        have hk := hz.2 k; rw [eval_stdSlackConstraint, sub_eq_zero] at hk; exact hk ▸ hz.1.2 k⟩)
    (fun w hw ↦ ⟨fun k ↦ MvPolynomial.eval w (f k), mem_popFeasibleSet_iff.mpr
      ⟨mem_stdSlackDomain_iff.mpr ⟨by simpa using hw.1, fun k ↦ by simpa using hw.2 k⟩,
        fun k ↦ by rw [eval_stdSlackConstraint]; simp⟩⟩)

/-- Squared-slack equality POP optimal value equals the inequality POP optimal value. -/
theorem sqSlackPopOptVal_eq_ineqPopOptVal {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    sqSlackPopOptVal D f₀ f = ineqPopOptVal D f₀ f :=
  slackPopOptVal_aux D f₀ f
    (fun z hz ↦ by
      rw [mem_popFeasibleSet_iff, mem_sqSlackDomain_iff] at hz
      exact ⟨hz.1, fun k ↦ by
        have hk := hz.2 k; rw [eval_sqSlackConstraint, sub_eq_zero] at hk; exact hk ▸ sq_nonneg _⟩)
    (fun w hw ↦ ⟨fun k ↦ √(MvPolynomial.eval w (f k)), mem_popFeasibleSet_iff.mpr
      ⟨mem_sqSlackDomain_iff.mpr (by simpa using hw.1),
        fun k ↦ by rw [eval_sqSlackConstraint]; simp [Real.sq_sqrt (hw.2 k)]⟩⟩)

/-- Standard-slack and squared-slack POP reformulations have identical optimal value. -/
theorem stdSlackPopOptVal_eq_sqSlackPopOptVal {n m : ℕ} (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    stdSlackPopOptVal D f₀ f = sqSlackPopOptVal D f₀ f :=
  (stdSlackPopOptVal_eq_ineqPopOptVal D f₀ f).trans
    (sqSlackPopOptVal_eq_ineqPopOptVal D f₀ f).symm

/-- Embeds homogenized base variable indices `Fin (n + 1)` into `Fin (n + m + 1)`. -/
def baseHomogVar {n m : ℕ} (j : Fin (n + 1)) : Fin (n + m + 1) := ⟨j.val, by omega⟩

/-- Embeds slack variable indices `Fin m` into `Fin (n + m + 1)` after base variables. -/
def slackHomogVar {n m : ℕ} (k : Fin m) : Fin (n + m + 1) := (Fin.natAdd n k).succ

theorem baseHomogVar_injective {n m : ℕ} :
    Function.Injective (baseHomogVar (n := n) (m := m)) := fun _ _ h ↦
  Fin.ext (by simpa [baseHomogVar] using congrArg Fin.val h)

theorem slackHomogVar_injective {n m : ℕ} :
    Function.Injective (slackHomogVar (n := n) (m := m)) := fun _ _ h ↦ Fin.ext <| by
  have hv := congrArg Fin.val h; dsimp [slackHomogVar] at hv; omega

theorem baseHomogVar_ne_slackHomogVar {n m : ℕ} (j : Fin (n + 1)) (k : Fin m) :
    baseHomogVar (n := n) (m := m) j ≠ slackHomogVar k := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [baseHomogVar, slackHomogVar] at hv; omega

/-- Embeds a degree-`τ` exponent `α : HomogExp n τ` into `HomogExp (n + m) τ` as
$\alpha \times 0$. -/
noncomputable def embedBaseExp {n τ : ℕ} (m : ℕ) (α : HomogExp n τ) : HomogExp (n + m) τ :=
  ⟨α.1.mapDomain baseHomogVar, by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact α.2⟩

@[simp] theorem embedBaseExp_base {n τ m : ℕ} (α : HomogExp n τ) (j : Fin (n + 1)) :
    (embedBaseExp m α).1 (baseHomogVar j) = α.1 j :=
  Finsupp.mapDomain_apply_of_injective (baseHomogVar_injective (n := n) (m := m)) α.1 j

@[simp] theorem embedBaseExp_slack {n τ m : ℕ} (α : HomogExp n τ) (k : Fin m) :
    (embedBaseExp m α).1 (slackHomogVar k) = 0 :=
  Finsupp.mapDomain_of_notMem_range α.1 _ fun ⟨j, hj⟩ ↦ baseHomogVar_ne_slackHomogVar j k hj

@[simp] theorem embedBaseExp_leadExp (n m τ : ℕ) :
    embedBaseExp m (leadExp n τ) = leadExp (n + m) τ := by
  apply Subtype.ext; dsimp [embedBaseExp]
  rw [leadExp_def, leadExp_def, Finsupp.mapDomain_single]; rfl

theorem embedBaseExp_injective {n τ : ℕ} (m : ℕ) :
    Function.Injective (embedBaseExp m : HomogExp n τ → HomogExp (n + m) τ) := fun α β h ↦
  Subtype.ext <| Finsupp.ext fun j ↦ by
    have hj := DFunLike.congr_fun (congrArg Subtype.val h) (baseHomogVar (m := m) j)
    rwa [embedBaseExp_base, embedBaseExp_base] at hj

private noncomputable def slackAtom {n m τ : ℕ} (a b : ℕ) (hab : a + b = τ) (k : Fin m) :
    HomogExp (n + m) τ :=
  ⟨Finsupp.single 0 a + Finsupp.single (slackHomogVar k) b, by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hab]⟩

/-- Standard-slack monomial exponent $e_1^{\tau - 1} \times e_k \in \mathcal{A}_\tau$. -/
noncomputable def stdSlackAtom (n m τ : ℕ) (hτ : 1 ≤ τ) (k : Fin m) : HomogExp (n + m) τ :=
  slackAtom (τ - 1) 1 (by omega) k

/-- Squared-slack monomial exponent $e_1^{\tau - 2} \times 2 e_k \in \mathcal{A}_\tau$. -/
noncomputable def sqSlackAtom (n m τ : ℕ) (hτ : 2 ≤ τ) (k : Fin m) : HomogExp (n + m) τ :=
  slackAtom (τ - 2) 2 (by omega) k

private theorem slackAtom_slack {n m τ a b : ℕ} (hab : a + b = τ) (k l : Fin m) :
    (slackAtom (n := n) a b hab k).1 (slackHomogVar l) = if k = l then b else 0 := by
  have h0 : (0 : Fin (n + m + 1)) ≠ slackHomogVar l :=
    (Fin.ext rfl : (0 : Fin (n + m + 1)) = baseHomogVar 0) ▸ baseHomogVar_ne_slackHomogVar 0 l
  dsimp [slackAtom]; rw [Finsupp.single_eq_of_ne h0.symm, zero_add]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl, slackHomogVar_injective.ne (Ne.symm hkl)]

@[simp] theorem stdSlackAtom_slack (n m τ : ℕ) (hτ : 1 ≤ τ) (k l : Fin m) :
    (stdSlackAtom n m τ hτ k).1 (slackHomogVar l) = if k = l then 1 else 0 :=
  slackAtom_slack (by omega) k l

@[simp] theorem sqSlackAtom_slack (n m τ : ℕ) (hτ : 2 ≤ τ) (k l : Fin m) :
    (sqSlackAtom n m τ hτ k).1 (slackHomogVar l) = if k = l then 2 else 0 :=
  slackAtom_slack (by omega) k l

private theorem slackAtom_base {n m τ a b : ℕ} (hab : a + b = τ) (k : Fin m) (j : Fin (n + 1)) :
    (slackAtom (n := n) a b hab k).1 (baseHomogVar j) = if j = 0 then a else 0 := by
  dsimp [slackAtom]; rw [Finsupp.single_eq_of_ne (baseHomogVar_ne_slackHomogVar j k), add_zero]
  by_cases hj : j = 0
  · subst hj; have hb0 : baseHomogVar (n := n) (m := m) 0 = 0 := Fin.ext rfl; simp [hb0]
  · simp [hj, show (0 : Fin (n + m + 1)) ≠ baseHomogVar j from fun h ↦
      hj (Fin.ext (congrArg Fin.val h).symm)]

/-- Extended monomial index set $\mathcal{A}_1$ for standard-slack reformulation. -/
noncomputable def stdSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) : Finset (HomogExp (n + m) τ) :=
  𝒜.image (embedBaseExp m) ∪ Finset.univ.image (stdSlackAtom n m τ (by omega))

/-- Extended monomial index set $\mathcal{A}_2$ for squared-slack reformulation. -/
noncomputable def sqSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) : Finset (HomogExp (n + m) τ) :=
  𝒜.image (embedBaseExp m) ∪ Finset.univ.image (sqSlackAtom n m τ hτ)

theorem embedBaseExp_mem_stdSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} {α : HomogExp n τ} (hα : α ∈ 𝒜) :
    embedBaseExp m α ∈ stdSlackExpSet m hτ 𝒜 :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hα)

theorem stdSlackAtom_mem_stdSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (k : Fin m) :
    stdSlackAtom n m τ (by omega) k ∈ stdSlackExpSet m hτ 𝒜 :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

theorem embedBaseExp_mem_sqSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} {α : HomogExp n τ} (hα : α ∈ 𝒜) :
    embedBaseExp m α ∈ sqSlackExpSet m hτ 𝒜 :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hα)

theorem sqSlackAtom_mem_sqSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (k : Fin m) :
    sqSlackAtom n m τ hτ k ∈ sqSlackExpSet m hτ 𝒜 :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

theorem leadExp_mem_stdSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜) :
    leadExp (n + m) τ ∈ stdSlackExpSet m hτ 𝒜 :=
  embedBaseExp_leadExp n m τ ▸ embedBaseExp_mem_stdSlackExpSet m hτ he

theorem leadExp_mem_sqSlackExpSet {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜) :
    leadExp (n + m) τ ∈ sqSlackExpSet m hτ 𝒜 :=
  embedBaseExp_leadExp n m τ ▸ embedBaseExp_mem_sqSlackExpSet m hτ he

private theorem embedBaseExp_ne_slackAtom {n m τ a b : ℕ} (hab : a + b = τ) (hb : b ≠ 0)
    (α : HomogExp n τ) (k : Fin m) : embedBaseExp m α ≠ slackAtom a b hab k := fun h ↦ by
  have hk := DFunLike.congr_fun (congrArg Subtype.val h) (slackHomogVar k)
  rw [embedBaseExp_slack, slackAtom_slack] at hk; simp at hk; exact hb hk.symm

private theorem slackAtom_injective {n m τ : ℕ} (a b : ℕ) (hab : a + b = τ) (hb : b ≠ 0) :
    Function.Injective (slackAtom (n := n) (m := m) a b hab) := fun k l h ↦ by
  by_contra hne
  have hk := DFunLike.congr_fun (congrArg Subtype.val h) (slackHomogVar k)
  rw [slackAtom_slack, slackAtom_slack] at hk
  split_ifs at hk with hkk hlk
  · exact hne hlk.symm
  · exact hb hk
  · exact False.elim (hkk rfl)
  · exact False.elim (hkk rfl)

private noncomputable def slackSumEquiv {n m τ a b : ℕ} (hab : a + b = τ) (hb : b ≠ 0)
    (𝒜 : Finset (HomogExp n τ)) :
    (𝒜 ⊕ Fin m) ≃ (𝒜.image (embedBaseExp m) ∪ Finset.univ.image (slackAtom a b hab) :
      Finset (HomogExp (n + m) τ)) := by
  classical
  let f := embedBaseExp (n := n) (τ := τ) m
  let g := slackAtom (n := n) (m := m) a b hab
  refine Equiv.ofBijective (fun x ↦ match x with
    | .inl α => ⟨f α.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ α.2)⟩
    | .inr k => ⟨g k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩)
    ⟨?_, ?_⟩
  · rintro (α₁ | k₁) (α₂ | k₂) h <;> have hv := congrArg Subtype.val h
    · exact congrArg Sum.inl (Subtype.ext (embedBaseExp_injective m hv))
    · exact False.elim (embedBaseExp_ne_slackAtom hab hb α₁.1 k₂ hv)
    · exact False.elim (embedBaseExp_ne_slackAtom hab hb α₂.1 k₁ hv.symm)
    · exact congrArg Sum.inr (slackAtom_injective a b hab hb hv)
  · rintro ⟨z, hz⟩
    rcases Finset.mem_union.mp hz with hL | hR
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hL; exact ⟨.inl ⟨α, hα⟩, rfl⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hR; exact ⟨.inr k, rfl⟩

/-- Canonical decomposition of `stdSlackExpSet` as `𝒜 ⊕ Fin m`. -/
noncomputable def stdSlackSumEquiv {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) : (𝒜 ⊕ Fin m) ≃ stdSlackExpSet m hτ 𝒜 :=
  slackSumEquiv (by omega) one_ne_zero 𝒜

/-- Canonical decomposition of `sqSlackExpSet` as `𝒜 ⊕ Fin m`. -/
noncomputable def sqSlackSumEquiv {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) : (𝒜 ⊕ Fin m) ≃ sqSlackExpSet m hτ 𝒜 :=
  slackSumEquiv (by omega) two_ne_zero 𝒜

private theorem stdSlackSumEquiv_inl {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ) (𝒜 : Finset (HomogExp n τ))
    (α : 𝒜) : (stdSlackSumEquiv m hτ 𝒜 (.inl α)).1 = embedBaseExp m α.1 := rfl
private theorem stdSlackSumEquiv_inr {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ) (𝒜 : Finset (HomogExp n τ))
    (k : Fin m) : (stdSlackSumEquiv m hτ 𝒜 (.inr k)).1 = stdSlackAtom n m τ (by omega) k := rfl
private theorem sqSlackSumEquiv_inl {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ) (𝒜 : Finset (HomogExp n τ))
    (α : 𝒜) : (sqSlackSumEquiv m hτ 𝒜 (.inl α)).1 = embedBaseExp m α.1 := rfl
private theorem sqSlackSumEquiv_inr {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ) (𝒜 : Finset (HomogExp n τ))
    (k : Fin m) : (sqSlackSumEquiv m hτ 𝒜 (.inr k)).1 = sqSlackAtom n m τ hτ k := rfl

/-- Canonical bijection $\mathcal{A}_1 \simeq \mathcal{A}_2$ identifying each standard-slack
atom $e_1^{\tau-1} \times e_k$ with its squared-slack atom $e_1^{\tau-2} \times 2 e_k$. -/
noncomputable def slackExpEquiv {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) : stdSlackExpSet m hτ 𝒜 ≃ sqSlackExpSet m hτ 𝒜 :=
  (stdSlackSumEquiv m hτ 𝒜).symm.trans (sqSlackSumEquiv m hτ 𝒜)

@[simp] theorem slackExpEquiv_embedBaseExp {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (α : 𝒜) :
    slackExpEquiv m hτ 𝒜 ⟨embedBaseExp m α.1, embedBaseExp_mem_stdSlackExpSet m hτ α.2⟩ =
      ⟨embedBaseExp m α.1, embedBaseExp_mem_sqSlackExpSet m hτ α.2⟩ := by
  change sqSlackSumEquiv m hτ 𝒜
      ((stdSlackSumEquiv m hτ 𝒜).symm (stdSlackSumEquiv m hτ 𝒜 (.inl α))) = _
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem slackExpEquiv_stdSlackAtom {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (k : Fin m) :
    slackExpEquiv m hτ 𝒜 ⟨stdSlackAtom n m τ (by omega) k,
        stdSlackAtom_mem_stdSlackExpSet m hτ 𝒜 k⟩ =
      ⟨sqSlackAtom n m τ hτ k, sqSlackAtom_mem_sqSlackExpSet m hτ 𝒜 k⟩ := by
  change sqSlackSumEquiv m hτ 𝒜
      ((stdSlackSumEquiv m hτ 𝒜).symm (stdSlackSumEquiv m hτ 𝒜 (.inr k))) = _
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem slackExpEquiv_leadExp {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜) :
    slackExpEquiv m hτ 𝒜 ⟨leadExp (n + m) τ, leadExp_mem_stdSlackExpSet m hτ he⟩ =
      ⟨leadExp (n + m) τ, leadExp_mem_sqSlackExpSet m hτ he⟩ := by
  have h1 : (⟨leadExp (n + m) τ, leadExp_mem_stdSlackExpSet m hτ he⟩ : stdSlackExpSet m hτ 𝒜) =
      ⟨embedBaseExp m (leadExp n τ), embedBaseExp_mem_stdSlackExpSet m hτ he⟩ :=
    Subtype.ext (embedBaseExp_leadExp n m τ).symm
  rw [h1]; exact (slackExpEquiv_embedBaseExp m hτ 𝒜 ⟨leadExp n τ, he⟩).trans
    (Subtype.ext (embedBaseExp_leadExp n m τ))

private theorem fin_cases_base_or_slack {n m : ℕ} (q : Fin (n + m + 1)) :
    (∃ j : Fin (n + 1), q = baseHomogVar j) ∨ (∃ k : Fin m, q = slackHomogVar k) :=
  if hq : q.val < n + 1 then Or.inl ⟨⟨q.val, hq⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨q.val - (n + 1), by omega⟩, Fin.ext (by dsimp [slackHomogVar]; omega)⟩

private def slackWeight {α : Type*} {m : ℕ} : α ⊕ Fin m → ℕ | .inl _ => 0 | .inr _ => 1

/-- Pairwise exponent-sum equality on $\mathcal{A}_1$ is equivalent to pairwise exponent-sum
equality on $\mathcal{A}_2$ under `slackExpEquiv`. -/
theorem slackExpEquiv_add_eq_iff {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (u v u' v' : stdSlackExpSet m hτ 𝒜) :
    (slackExpEquiv m hτ 𝒜 u).1.1 + (slackExpEquiv m hτ 𝒜 v).1.1 =
        (slackExpEquiv m hτ 𝒜 u').1.1 + (slackExpEquiv m hτ 𝒜 v').1.1 ↔
      u.1.1 + v.1.1 = u'.1.1 + v'.1.1 := by
  obtain ⟨su, rfl⟩ := (stdSlackSumEquiv m hτ 𝒜).surjective u
  obtain ⟨sv, rfl⟩ := (stdSlackSumEquiv m hτ 𝒜).surjective v
  obtain ⟨su', rfl⟩ := (stdSlackSumEquiv m hτ 𝒜).surjective u'
  obtain ⟨sv', rfl⟩ := (stdSlackSumEquiv m hτ 𝒜).surjective v'
  simp only [slackExpEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hslk : ∀ a (k : Fin m), (sqSlackSumEquiv m hτ 𝒜 a).1.1 (slackHomogVar k) =
      2 * (stdSlackSumEquiv m hτ 𝒜 a).1.1 (slackHomogVar k) := by
    rintro (α | k₀) k <;>
      simp [stdSlackSumEquiv_inl, stdSlackSumEquiv_inr, sqSlackSumEquiv_inl, sqSlackSumEquiv_inr]
  have hwt : ∀ a, ∑ k : Fin m, (stdSlackSumEquiv m hτ 𝒜 a).1.1 (slackHomogVar k) =
      slackWeight a := by
    rintro (α | k₀) <;> simp [stdSlackSumEquiv_inl, stdSlackSumEquiv_inr, slackWeight]
  have hbas : ∀ a (j : Fin (n + 1)),
      (sqSlackSumEquiv m hτ 𝒜 a).1.1 (baseHomogVar j) + (if j = 0 then slackWeight a else 0) =
        (stdSlackSumEquiv m hτ 𝒜 a).1.1 (baseHomogVar j) := by
    rintro (α | k₀) j
    · simp [stdSlackSumEquiv_inl, sqSlackSumEquiv_inl, slackWeight]
    · simp only [sqSlackSumEquiv_inr, stdSlackSumEquiv_inr, sqSlackAtom, stdSlackAtom,
        slackAtom_base, slackWeight]; split_ifs <;> omega
  refine ⟨fun h ↦ Finsupp.ext fun q ↦ ?_, fun h ↦ Finsupp.ext fun q ↦ ?_⟩ <;>
    rcases fin_cases_base_or_slack q with ⟨j, rfl⟩ | ⟨k, rfl⟩ <;>
    [skip; (have hk := DFunLike.congr_fun h (slackHomogVar k)
            simp only [Finsupp.add_apply, hslk] at hk ⊢; omega);
     skip; (have hk := DFunLike.congr_fun h (slackHomogVar k)
            simp only [Finsupp.add_apply, hslk] at hk ⊢; omega)]
  · have hs := congrArg (fun f : Fin (n + m + 1) →₀ ℕ ↦ ∑ k, f (slackHomogVar k)) h
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, hslk, ← Finset.mul_sum, hwt] at hs
    have hj := DFunLike.congr_fun h (baseHomogVar j); simp only [Finsupp.add_apply] at hj ⊢
    have h1 := hbas su j; have h2 := hbas sv j; have h3 := hbas su' j; have h4 := hbas sv' j
    split_ifs at h1 h2 h3 h4 <;> omega
  · have hs := congrArg (fun f : Fin (n + m + 1) →₀ ℕ ↦ ∑ k, f (slackHomogVar k)) h
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, hwt] at hs
    have hj := DFunLike.congr_fun h (baseHomogVar j); simp only [Finsupp.add_apply] at hj ⊢
    have h1 := hbas su j; have h2 := hbas sv j; have h3 := hbas su' j; have h4 := hbas sv' j
    split_ifs at h1 h2 h3 h4 <;> omega

/-- Isometric linear equivalence $\mathbb{S}^{\mathcal{A}_1} \simeq_{\ell_2}
\mathbb{S}^{\mathcal{A}_2}$ induced by `slackExpEquiv`. -/
noncomputable def slackSymmEquiv {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) :
    Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜) ≃ₗᵢ[ℝ]
      Matrix.SymmFrobenius (sqSlackExpSet m hτ 𝒜) :=
  symmFrobeniusCongr (slackExpEquiv m hτ 𝒜)

@[simp] theorem toMatrix_slackSymmEquiv_apply {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (X : Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜))
    (u v : sqSlackExpSet m hτ 𝒜) :
    (slackSymmEquiv m hτ 𝒜 X).toMatrix u v =
      X.toMatrix ((slackExpEquiv m hτ 𝒜).symm u) ((slackExpEquiv m hτ 𝒜).symm v) :=
  toMatrix_symmFrobeniusCongr_apply (slackExpEquiv m hτ 𝒜) X u v

/-- `slackSymmEquiv` preserves the positive semidefinite cone. -/
theorem slackSymmEquiv_mem_psdCone_iff {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (X : Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜)) :
    slackSymmEquiv m hτ 𝒜 X ∈ ProperCone.psdCone (sqSlackExpSet m hτ 𝒜) ↔
      X ∈ ProperCone.psdCone (stdSlackExpSet m hτ 𝒜) :=
  symmFrobeniusCongr_mem_psdCone_iff (slackExpEquiv m hτ 𝒜) X

/-- `slackSymmEquiv` preserves the monomial-consistency subspace
$\mathcal{L}^{\mathcal{A}_1} \leftrightarrow \mathcal{L}^{\mathcal{A}_2}$. -/
theorem slackSymmEquiv_mem_consistencySubspace_iff {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    (𝒜 : Finset (HomogExp n τ)) (X : Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜)) :
    slackSymmEquiv m hτ 𝒜 X ∈ consistencySubspace (sqSlackExpSet m hτ 𝒜) ↔
      X ∈ consistencySubspace (stdSlackExpSet m hτ 𝒜) :=
  symmFrobeniusCongr_consistencySubspace_iff (slackExpEquiv m hτ 𝒜)
    (slackExpEquiv_add_eq_iff m hτ 𝒜) X

/-- `slackSymmEquiv` maps `normMatrix` on $\mathcal{A}_1$ to `normMatrix` on $\mathcal{A}_2$. -/
@[simp] theorem slackSymmEquiv_normMatrix {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜) :
    slackSymmEquiv m hτ 𝒜
        (normMatrix (stdSlackExpSet m hτ 𝒜) (leadExp_mem_stdSlackExpSet m hτ he)) =
      normMatrix (sqSlackExpSet m hτ 𝒜) (leadExp_mem_sqSlackExpSet m hτ he) :=
  symmFrobeniusCongr_normMatrix (slackExpEquiv m hτ 𝒜) (slackExpEquiv_leadExp m hτ he)

private noncomputable def padLeftSymm {ι : Type*} (m : ℕ) (Q : Matrix.SymmFrobenius ι) :
    Matrix.SymmFrobenius (ι ⊕ Fin m) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun (a b : ι ⊕ Fin m) ↦ match a, b with
      | .inl α, .inl β => Q.toMatrix α β | _, _ => 0)
    (by ext (α | _) (β | _) <;> simp [Q.toMatrix_apply_comm])

@[simp] private theorem padLeftSymm_apply {ι : Type*} (m : ℕ) (Q : Matrix.SymmFrobenius ι)
    (a b : ι ⊕ Fin m) : (padLeftSymm m Q).toMatrix a b =
      match a, b with | .inl α, .inl β => Q.toMatrix α β | _, _ => 0 :=
  congrFun (congrFun (Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _) a) b

/-- Zero-pads a symmetric matrix on $\mathcal{A}$ to $\mathcal{A}_1$. -/
noncomputable def liftBaseSymmStd {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (Q : Matrix.SymmFrobenius 𝒜) :
    Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜) :=
  symmFrobeniusCongr (stdSlackSumEquiv m hτ 𝒜) (padLeftSymm m Q)

/-- Zero-pads a symmetric matrix on $\mathcal{A}$ to $\mathcal{A}_2$. -/
noncomputable def liftBaseSymmSq {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (Q : Matrix.SymmFrobenius 𝒜) :
    Matrix.SymmFrobenius (sqSlackExpSet m hτ 𝒜) :=
  slackSymmEquiv m hτ 𝒜 (liftBaseSymmStd m hτ Q)

/-- Standard-slack homogenized constraint matrix representing
$\bar{f}_k(x) - x_0^{2\tau-1} u_k$. -/
noncomputable def stdSlackConstraintMat {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    (Qf : Fin m → Matrix.SymmFrobenius 𝒜) (k : Fin m) :
    Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜) :=
  liftBaseSymmStd m hτ (Qf k) -
    (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle
      ⟨leadExp (n + m) τ, leadExp_mem_stdSlackExpSet m hτ he⟩
      ⟨stdSlackAtom n m τ (by omega) k, stdSlackAtom_mem_stdSlackExpSet m hτ 𝒜 k⟩

/-- Squared-slack homogenized constraint matrix representing
$\bar{f}_k(x) - x_0^{2\tau-2} v_k^2$. -/
noncomputable def sqSlackConstraintMat {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    (Qf : Fin m → Matrix.SymmFrobenius 𝒜) (k : Fin m) :
    Matrix.SymmFrobenius (sqSlackExpSet m hτ 𝒜) :=
  liftBaseSymmSq m hτ (Qf k) -
    (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle
      ⟨leadExp (n + m) τ, leadExp_mem_sqSlackExpSet m hτ he⟩
      ⟨sqSlackAtom n m τ hτ k, sqSlackAtom_mem_sqSlackExpSet m hτ 𝒜 k⟩

@[simp] theorem slackSymmEquiv_stdSlackConstraintMat {n τ : ℕ} (m : ℕ) (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    (Qf : Fin m → Matrix.SymmFrobenius 𝒜) (k : Fin m) :
    slackSymmEquiv m hτ 𝒜 (stdSlackConstraintMat m hτ he Qf k) =
      sqSlackConstraintMat m hτ he Qf k := by
  classical
  dsimp [stdSlackConstraintMat, sqSlackConstraintMat, liftBaseSymmSq]
  rw [map_sub, map_smul]; congr 2; ext u v
  simp only [toMatrix_slackSymmEquiv_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
    Equiv.symm_apply_eq, slackExpEquiv_leadExp m hτ he, slackExpEquiv_stdSlackAtom]

private theorem evalExp_embedBaseExp {n τ m : ℕ} (z : Fin (n + m + 1) → ℝ) (α : HomogExp n τ) :
    evalExp z (embedBaseExp m α).1 = evalExp (fun j ↦ z (baseHomogVar j)) α.1 := by
  rw [evalExp_def, ← Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  dsimp [embedBaseExp]
  rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← evalExp_def]

private theorem inner_padLeftSymm_liftedMonomialMatrix {n τ m : ℕ}
    {𝒜 : Finset (HomogExp n τ)} {𝒜' : Finset (HomogExp (n + m) τ)}
    (e : 𝒜 ⊕ Fin m ≃ 𝒜') (he : ∀ α : 𝒜, (e (.inl α)).1 = embedBaseExp m α.1)
    (Q : Matrix.SymmFrobenius 𝒜) (z : Fin (n + m + 1) → ℝ) :
    inner ℝ (symmFrobeniusCongr e (padLeftSymm m Q)) (liftedMonomialMatrix 𝒜' z) =
      inner ℝ Q (liftedMonomialMatrix 𝒜 (fun j ↦ z (baseHomogVar j))) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum,
    ← Equiv.sum_comp e, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun (_ : Fin m) _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      rw [toMatrix_symmFrobeniusCongr_apply, Equiv.symm_apply_apply, padLeftSymm_apply]
      cases e.symm v <;> simp), add_zero]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.sum_eq_zero (fun (_ : Fin m) _ ↦ by
    simp [toMatrix_symmFrobeniusCongr_apply]), add_zero]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [toMatrix_symmFrobeniusCongr_apply, Equiv.symm_apply_apply, padLeftSymm_apply,
    toMatrix_liftedMonomialMatrix_apply, he, evalExp_embedBaseExp]

private theorem evalExp_single {m : ℕ} (z : Fin m → ℝ) (q : Fin m) (k : ℕ) :
    evalExp z (Finsupp.single q k) = z q ^ k := by
  rw [evalExp_def, Finset.prod_eq_single q (fun _ _ hb ↦ by simp [hb])
    (fun h ↦ False.elim (h (Finset.mem_univ q)))]; simp

private theorem inner_slackAtomConstraint_aux {n τ m : ℕ}
    {𝒜 : Finset (HomogExp n τ)} {𝒜' : Finset (HomogExp (n + m) τ)}
    (e : 𝒜 ⊕ Fin m ≃ 𝒜') (he : ∀ α : 𝒜, (e (.inl α)).1 = embedBaseExp m α.1)
    (hl : leadExp (n + m) τ ∈ 𝒜') {a b : ℕ} (hab : a + b = τ) (hb : b ≠ 0)
    (k : Fin m) (hmem : slackAtom a b hab k ∈ 𝒜') (f : MvPolynomial (Fin n) ℝ)
    (Q : Matrix.SymmFrobenius 𝒜)
    (hQ : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f) =
      inner ℝ Q (liftedMonomialMatrix 𝒜 x)) (z : Fin (n + m + 1) → ℝ) :
    inner ℝ (symmFrobeniusCongr e (padLeftSymm m Q) -
        (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle
          ⟨leadExp (n + m) τ, hl⟩ ⟨slackAtom a b hab k, hmem⟩)
        (liftedMonomialMatrix 𝒜' z) =
      MvPolynomial.eval (fun j ↦ z (baseHomogVar j)) (homogenizePoly (2 * τ) f) -
        z 0 ^ (τ + a) * z (slackHomogVar k) ^ b := by
  rw [inner_sub_left, inner_padLeftSymm_liftedMonomialMatrix e he, ← hQ, real_inner_smul_left]
  have hne : (⟨leadExp (n + m) τ, hl⟩ : 𝒜') ≠ ⟨slackAtom a b hab k, hmem⟩ := fun h ↦
    embedBaseExp_ne_slackAtom hab hb (leadExp n τ) k
      ((embedBaseExp_leadExp n m τ).trans (congrArg Subtype.val h))
  rw [Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hne, toMatrix_liftedMonomialMatrix_apply]
  have hsk : evalExp z (slackAtom (n := n) a b hab k).1 =
      z 0 ^ a * z (slackHomogVar k) ^ b := by
    change evalExp z (Finsupp.single 0 a + Finsupp.single (slackHomogVar k) b) = _
    rw [evalExp_add, evalExp_single, evalExp_single]
  change _ - (1 / 2 : ℝ) * (2 * (evalExp z (leadExp (n + m) τ).1 *
    evalExp z (slackAtom (n := n) a b hab k).1)) = _
  rw [evalExp_leadExp, hsk, pow_add]; ring

/-- Inner product of `stdSlackConstraintMat` against `liftedMonomialMatrix` evaluates
$\bar{f}_k(x) - x_0^{2\tau-1} u_k$. -/
theorem inner_stdSlackConstraintMat_liftedMonomialMatrix {n τ m : ℕ} (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    {f : Fin m → MvPolynomial (Fin n) ℝ} {Qf : Fin m → Matrix.SymmFrobenius 𝒜}
    (hQf : ∀ k x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f k)) =
      inner ℝ (Qf k) (liftedMonomialMatrix 𝒜 x))
    (k : Fin m) (z : Fin (n + m + 1) → ℝ) :
    inner ℝ (stdSlackConstraintMat m hτ he Qf k)
        (liftedMonomialMatrix (stdSlackExpSet m hτ 𝒜) z) =
      MvPolynomial.eval (fun j ↦ z (baseHomogVar j)) (homogenizePoly (2 * τ) (f k)) -
        z 0 ^ (2 * τ - 1) * z (slackHomogVar k) := by
  have h := inner_slackAtomConstraint_aux (stdSlackSumEquiv m hτ 𝒜) (fun _ ↦ rfl)
    (leadExp_mem_stdSlackExpSet m hτ he) (by omega) one_ne_zero k
    (stdSlackAtom_mem_stdSlackExpSet m hτ 𝒜 k) (f k) (Qf k) (hQf k) z
  simpa [stdSlackConstraintMat, liftBaseSymmStd, stdSlackAtom,
    show τ + (τ - 1) = 2 * τ - 1 by omega] using h

/-- Inner product of `sqSlackConstraintMat` against `liftedMonomialMatrix` evaluates
$\bar{f}_k(x) - x_0^{2\tau-2} v_k^2$. -/
theorem inner_sqSlackConstraintMat_liftedMonomialMatrix {n τ m : ℕ} (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    {f : Fin m → MvPolynomial (Fin n) ℝ} {Qf : Fin m → Matrix.SymmFrobenius 𝒜}
    (hQf : ∀ k x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f k)) =
      inner ℝ (Qf k) (liftedMonomialMatrix 𝒜 x))
    (k : Fin m) (z : Fin (n + m + 1) → ℝ) :
    inner ℝ (sqSlackConstraintMat m hτ he Qf k)
        (liftedMonomialMatrix (sqSlackExpSet m hτ 𝒜) z) =
      MvPolynomial.eval (fun j ↦ z (baseHomogVar j)) (homogenizePoly (2 * τ) (f k)) -
        z 0 ^ (2 * τ - 2) * z (slackHomogVar k) ^ 2 := by
  have hsq : liftBaseSymmSq m hτ (Qf k) =
      symmFrobeniusCongr (sqSlackSumEquiv m hτ 𝒜) (padLeftSymm m (Qf k)) := by
    ext u v; rw [liftBaseSymmSq, liftBaseSymmStd, toMatrix_slackSymmEquiv_apply,
      toMatrix_symmFrobeniusCongr_apply, toMatrix_symmFrobeniusCongr_apply]
    dsimp [slackExpEquiv]; simp only [Equiv.symm_apply_apply]
  have h := inner_slackAtomConstraint_aux (sqSlackSumEquiv m hτ 𝒜) (fun _ ↦ rfl)
    (leadExp_mem_sqSlackExpSet m hτ he) (by omega) two_ne_zero k
    (sqSlackAtom_mem_sqSlackExpSet m hτ 𝒜 k) (f k) (Qf k) (hQf k) z
  dsimp [sqSlackConstraintMat]; rw [hsq]
  simpa [sqSlackAtom, show τ + (τ - 2) = 2 * τ - 2 by omega] using h

/-- When the polyhedral constraint set, facial rows, objective, and equality matrices match under
`slackSymmEquiv`, the standard-slack and squared-slack polyhedral-SDP relaxations have identical
optimal values. -/
theorem polySdpOptVal_stdSlack_eq_sqSlack {n τ m r l : ℕ} (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    (Pcone : Set (Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜)))
    (A : Matrix (Fin r) (stdSlackExpSet m hτ 𝒜) ℝ)
    (Q0 : Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜))
    (Q : Fin l → Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜)) :
    polySdpOptVal (stdSlackExpSet m hτ 𝒜) (leadExp_mem_stdSlackExpSet m hτ he) Pcone A Q0 Q =
      polySdpOptVal (sqSlackExpSet m hτ 𝒜) (leadExp_mem_sqSlackExpSet m hτ he)
        (slackSymmEquiv m hτ 𝒜 '' Pcone) (A.submatrix id (slackExpEquiv m hτ 𝒜).symm)
        (slackSymmEquiv m hτ 𝒜 Q0) (fun i ↦ slackSymmEquiv m hτ 𝒜 (Q i)) := by
  refine polySdpOptVal_congr (slackExpEquiv m hτ 𝒜) (slackSymmEquiv_normMatrix m hτ he)
    (slackSymmEquiv_mem_consistencySubspace_iff m hτ 𝒜) (fun X ↦ ?_) (fun X ↦ ?_) Q0 Q
  · exact ⟨fun ⟨_, hX₀, hEq⟩ ↦ ((slackSymmEquiv m hτ 𝒜).injective hEq) ▸ hX₀,
      Set.mem_image_of_mem _⟩
  · let e := slackExpEquiv m hτ 𝒜
    have hmul : A.submatrix id e.symm * (slackSymmEquiv m hτ 𝒜 X).toMatrix =
        (A * X.toMatrix).submatrix id e.symm := Matrix.ext fun p v ↦ by
      rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
      exact Equiv.sum_comp e.symm fun u ↦ A p u * X.toMatrix u (e.symm v)
    change A.submatrix id e.symm * (slackSymmEquiv m hτ 𝒜 X).toMatrix = 0 ↔ A * X.toMatrix = 0
    rw [hmul]; refine ⟨fun h ↦ Matrix.ext fun p u ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    simpa using congrFun (congrFun h p) (e u)

/-- Applying `polySdpOptVal_stdSlack_eq_sqSlack` to the homogenized constraint family containing
`stdSlackConstraintMat` maps it directly to `sqSlackConstraintMat` (`Figure 1`). -/
theorem polySdpOptVal_stdSlack_eq_sqSlack_constraints {n τ m r l : ℕ} (hτ : 2 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    (Pcone : Set (Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜)))
    (A : Matrix (Fin r) (stdSlackExpSet m hτ 𝒜) ℝ)
    (Q0 : Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜))
    (Qeq : Fin l → Matrix.SymmFrobenius (stdSlackExpSet m hτ 𝒜))
    (Qf : Fin m → Matrix.SymmFrobenius 𝒜) :
    polySdpOptVal (stdSlackExpSet m hτ 𝒜) (leadExp_mem_stdSlackExpSet m hτ he) Pcone A Q0
        (Sum.elim Qeq (stdSlackConstraintMat m hτ he Qf) ∘ (finSumFinEquiv).symm) =
      polySdpOptVal (sqSlackExpSet m hτ 𝒜) (leadExp_mem_sqSlackExpSet m hτ he)
        (slackSymmEquiv m hτ 𝒜 '' Pcone) (A.submatrix id (slackExpEquiv m hτ 𝒜).symm)
        (slackSymmEquiv m hτ 𝒜 Q0)
        (Sum.elim (fun i ↦ slackSymmEquiv m hτ 𝒜 (Qeq i))
          (sqSlackConstraintMat m hτ he Qf) ∘ (finSumFinEquiv).symm) := by
  have h := polySdpOptVal_stdSlack_eq_sqSlack hτ he Pcone A Q0
    (Sum.elim Qeq (stdSlackConstraintMat m hτ he Qf) ∘ (finSumFinEquiv).symm)
  refine h.trans (congrArg (polySdpOptVal _ _ _ _ _) (funext fun i ↦ ?_))
  dsimp only [Function.comp_def]
  rcases (finSumFinEquiv).symm i with j | k <;> simp

end Papers.arxiv_2512_06359
