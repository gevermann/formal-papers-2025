module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuan-Cheng Chien, Ming-Hsuan Kang,
   "Spherical 2-Designs from Finite Group Orbits", arXiv:2508.12580,
   https://arxiv.org/abs/2508.12580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12580.SchurOrthogonality

/-!
# Isotypic Component Characterization and Main Classification (`arXiv:2508.12580`)

Classification of spherical 2-designs arising as finite group orbits within single isotypic
components $\mathrm{Mat}_{n \times m}(D)$ and across general representations
$V \subset \mathbb{R}[G]_0$:

1. **Matrix-space carrier `DMatrix t n m` and left $G$-action**:
   Euclidean real inner product space structure on $\mathrm{Mat}_{n \times m}(D)$, real dimension
   $\dim_{\mathbb{R}} \mathrm{Mat}_{n \times m}(D) = nmd$, squared Frobenius norm
   $\|M\|_F^2 = \mathrm{Re}(\mathrm{tr}(\overline{M}^\top M))$, and left multiplication
   representation `leftMatrixMulRep`.
2. **Stiefel-to-unitary extension and column projection $\pi_{n, m}^D$**:
   `projFirstCols` and `exists_isDUnitary_of_conjTranspose_mul_eq_one` extending $m \le n$
   $D$-orthonormal columns in $D^n$ to a $D$-unitary matrix $U \in \mathrm{O}_D(n)$.
3. **Theorem 3.6**:
   `isotypic_isOrbitTwoDesign_iff` proving that for $M \in \mathrm{Mat}_{n \times m}(D)$ with
   $\|M\|_F = 1$, the orbit $GM$ is a spherical 2-design in $\mathbb{R}^{nmd}$ if and only if
   $\overline{M}^\top M = \frac{1}{m} I_m$, together with the square unitary specialization
   ($m = n$) and projection realization
   $GM = \pi_{n, m}^D(\{\frac{1}{\sqrt{m}} \rho(g) U \mid g \in G\})$
   (`isotypic_twoDesign_eq_proj_unitary`).
4. **Theorem 1.1**:
   `main_classification_twoDesign` classifying all spherical 2-design orbits $Gv \subset S(V)$
   via the orthogonal isotypic decomposition $V = \bigoplus_i V_i$ and unitary projections
   $\bigoplus_i \sqrt{\frac{n_i d_i}{\dim V}} \cdot \pi_{n_i, m_i}^{D_i}(U_i)$.

## Main declarations
* `Papers.arxiv_2508_12580.DMatrix`, `Papers.arxiv_2508_12580.leftMatrixMulRep`,
  `Papers.arxiv_2508_12580.projFirstCols`.
* `Papers.arxiv_2508_12580.exists_isDUnitary_of_conjTranspose_mul_eq_one`.
* `Papers.arxiv_2508_12580.isotypic_isOrbitTwoDesign_iff`,
  `Papers.arxiv_2508_12580.isotypic_isOrbitTwoDesign_square_iff`,
  `Papers.arxiv_2508_12580.isotypic_twoDesign_eq_proj_unitary`.
* `Papers.arxiv_2508_12580.IsotypicComponentModel`,
  `Papers.arxiv_2508_12580.main_classification_twoDesign`.

## Source correspondence
* `main.tex` (`arXiv:2508.12580`, Section 1 & Section 3.3–3.4):
  * Theorem 3.6 (`\label{thm:isotypic-2design}`, lines 544–686): `isotypic_isOrbitTwoDesign_iff`,
    `isotypic_isOrbitTwoDesign_square_iff`, `isotypic_twoDesign_eq_proj_unitary`.
  * Theorem 1.1 (`\label{thm:main2}`, lines 80–100 & 688–703): `IsotypicComponentModel`,
    `main_classification_twoDesign`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix MonoidAlgebra
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2508_12580

/-! ### 1. Matrix Carrier `DMatrix t n m` and Left Multiplication Representation -/

/-- The real Euclidean matrix space $\mathrm{Mat}_{n \times m}(D)$ over $D = t.\mathrm{Carrier}$. -/
def DMatrix (t : FrobeniusSchurType) (n m : ℕ) : Type :=
  WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))

namespace DMatrix

instance instAddCommGroup (t : FrobeniusSchurType) (n m : ℕ) : AddCommGroup (DMatrix t n m) :=
  inferInstanceAs (AddCommGroup (WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))))
instance instModuleReal (t : FrobeniusSchurType) (n m : ℕ) : Module ℝ (DMatrix t n m) :=
  inferInstanceAs (Module ℝ (WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))))
instance instNormedAddCommGroup (t : FrobeniusSchurType) (n m : ℕ) :
    NormedAddCommGroup (DMatrix t n m) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))))
instance instInnerProductSpace (t : FrobeniusSchurType) (n m : ℕ) :
    InnerProductSpace ℝ (DMatrix t n m) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))))
instance instFiniteDimensional (t : FrobeniusSchurType) (n m : ℕ) :
    FiniteDimensional ℝ (DMatrix t n m) :=
  inferInstanceAs (FiniteDimensional ℝ (WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))))

/-- Entrywise access `M k i` for `M : DMatrix t n m`. -/
def entry {t : FrobeniusSchurType} {n m : ℕ} (M : DMatrix t n m) (k : Fin n) (i : Fin m) :
    t.Carrier := (M.ofLp k).ofLp i

/-- Construct `M : DMatrix t n m` from an entry function `Fin n → Fin m → t.Carrier`. -/
def ofFn {t : FrobeniusSchurType} {n m : ℕ} (f : Fin n → Fin m → t.Carrier) : DMatrix t n m :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun i ↦ f k i

@[ext] theorem ext {t : FrobeniusSchurType} {n m : ℕ} {A B : DMatrix t n m}
    (h : ∀ k i, entry A k i = entry B k i) : A = B :=
  WithLp.ofLp_injective 2 (funext fun k ↦ WithLp.ofLp_injective 2 (funext fun i ↦ h k i))

@[simp] theorem entry_ofFn {t : FrobeniusSchurType} {n m : ℕ}
    (f : Fin n → Fin m → t.Carrier) (k : Fin n) (i : Fin m) : entry (ofFn f) k i = f k i := rfl
@[simp] theorem entry_zero {t : FrobeniusSchurType} {n m : ℕ} (k : Fin n) (i : Fin m) :
    entry (0 : DMatrix t n m) k i = 0 := rfl
@[simp] theorem entry_add {t : FrobeniusSchurType} {n m : ℕ} (A B : DMatrix t n m)
    (k : Fin n) (i : Fin m) : entry (A + B) k i = entry A k i + entry B k i := rfl
@[simp] theorem entry_sum {t : FrobeniusSchurType} {n m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → DMatrix t n m) (k : Fin n) (i : Fin m) :
    entry (∑ x ∈ s, f x) k i = ∑ x ∈ s, entry (f x) k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entry_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, entry_add, ih]
@[simp] theorem entry_smul {t : FrobeniusSchurType} {n m : ℕ} (r : ℝ) (A : DMatrix t n m)
    (k : Fin n) (i : Fin m) : entry (r • A) k i = r • entry A k i := rfl

/-- View an element of `DMatrix t n m` as an $n \times m$ matrix over `t.Carrier`. -/
def toMatrix {t : FrobeniusSchurType} {n m : ℕ} (M : DMatrix t n m) :
    Matrix (Fin n) (Fin m) t.Carrier := fun k i ↦ entry M k i

/-- View an $n \times m$ matrix over `t.Carrier` as an element of `DMatrix t n m`. -/
def ofMatrix {t : FrobeniusSchurType} {n m : ℕ} (M : Matrix (Fin n) (Fin m) t.Carrier) :
    DMatrix t n m := ofFn M

@[simp] theorem toMatrix_apply {t : FrobeniusSchurType} {n m : ℕ} (M : DMatrix t n m)
    (k : Fin n) (i : Fin m) : toMatrix M k i = entry M k i := rfl
@[simp] theorem ofMatrix_apply {t : FrobeniusSchurType} {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) t.Carrier) (k : Fin n) (i : Fin m) :
    entry (ofMatrix M) k i = M k i := rfl

/-- Real dimension $\dim_{\mathbb{R}} \mathrm{Mat}_{n \times m}(D) = n \cdot m \cdot d$. -/
theorem finrank_eq (t : FrobeniusSchurType) (n m : ℕ) :
    Module.finrank ℝ (DMatrix t n m) = n * m * t.dim := by
  change Module.finrank ℝ (WithLp 2 (Fin n → WithLp 2 (Fin m → t.Carrier))) = n * m * t.dim
  have heq1 := LinearEquiv.finrank_eq
    (WithLp.linearEquiv 2 ℝ (Fin n → WithLp 2 (Fin m → t.Carrier)))
  have heq2 : Module.finrank ℝ (WithLp 2 (Fin m → t.Carrier)) = m * t.dim := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin m → t.Carrier)),
      Module.finrank_pi_fintype ℝ]
    simp only [t.finrank_carrier, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [heq1, Module.finrank_pi_fintype ℝ]
  simp only [heq2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Real inner product on `DMatrix t n m` expanded entrywise. -/
theorem inner_eq_sum (t : FrobeniusSchurType) (n m : ℕ) (A B : DMatrix t n m) :
    ⟪A, B⟫_ℝ = ∑ k : Fin n, ∑ i : Fin m, ⟪entry A k i, entry B k i⟫_ℝ := rfl

/-- Squared Frobenius norm $\|M\|_F^2 = \sum_{k, i} \mathrm{Re}(\overline{M_{ki}} M_{ki})$. -/
theorem norm_sq_eq_sum_rePart (t : FrobeniusSchurType) (n m : ℕ) (M : DMatrix t n m) :
    ‖M‖ ^ 2 = ∑ k : Fin n, ∑ i : Fin m, t.rePart (star (entry M k i) * entry M k i) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact FrobeniusSchurType.inner_carrier_eq_rePart t (entry M k i) (entry M k i)

/-- If $\overline{M}^\top M = m^{-1} I_m$ with $m > 0$, then $\|M\|_F = 1$. -/
theorem norm_eq_one_of_conjTranspose_mul_eq {t : FrobeniusSchurType} {n m : ℕ} (hm : 0 < m)
    {M : DMatrix t n m}
    (hM : (toMatrix M)ᴴ * toMatrix M = ((m : ℝ)⁻¹) • (1 : Matrix (Fin m) (Fin m) t.Carrier)) :
    ‖M‖ = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsq : ‖M‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_rePart, Finset.sum_comm]
    have hcol : ∀ i : Fin m,
        ∑ k : Fin n, t.rePart (star (entry M k i) * entry M k i) = (m : ℝ)⁻¹ := fun i ↦ by
      have hii := congrFun (congrFun hM i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, toMatrix_apply] at hii
      rw [← map_sum, hii, Algebra.smul_def, mul_one, t.rePart_algebraMap]
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_ne]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg M])

/-- Standard real orthonormal basis vector $E_{ki}^{(a)} \in \mathrm{Mat}_{n \times m}(D)$. -/
def stdBasisVec (t : FrobeniusSchurType) (n m : ℕ)
    (k : Fin n) (i : Fin m) (a : Fin t.dim) : DMatrix t n m :=
  ofFn fun s j ↦ if s = k ∧ j = i then t.stdBasis a else 0

/-- Inner product with $E_{ki}^{(a)}$ extracts the real coordinate
$\mathrm{Re}(\overline{e_a} M_{ki})$. -/
theorem inner_stdBasisVec (t : FrobeniusSchurType) (n m : ℕ)
    (k : Fin n) (i : Fin m) (a : Fin t.dim) (M : DMatrix t n m) :
    ⟪stdBasisVec t n m k i a, M⟫_ℝ = realCoord t a (entry M k i) := by
  rw [inner_eq_sum, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp [stdBasisVec, FrobeniusSchurType.inner_carrier_eq_rePart t, realCoord_def]
    · intro j _ hji; simp [stdBasisVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro s _ hsk; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [stdBasisVec, hsk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Expansion of any $M \in \mathrm{Mat}_{n \times m}(D)$ in the real basis $\{E_{ki}^{(a)}\}$. -/
theorem eq_sum_stdBasisVec (t : FrobeniusSchurType) (n m : ℕ) (M : DMatrix t n m) :
    M = ∑ k : Fin n, ∑ i : Fin m, ∑ a : Fin t.dim,
      realCoord t a (entry M k i) • stdBasisVec t n m k i a := by
  ext s j
  simp only [entry_sum, entry_smul, stdBasisVec, entry_ofFn]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single j]
    · simp only [true_and, ↓reduceIte]
      exact eq_sum_realCoord_smul_stdBasis t (entry M s j)
    · intro i _ hij; simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hks
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    simp [Ne.symm hks]
  · intro hs; exact absurd (Finset.mem_univ s) hs

end DMatrix

/-- Left multiplication representation of `G` on `DMatrix t n m` induced by
`ρ : G →* Matrix (Fin n) (Fin n) t.Carrier`. -/
def leftMatrixMulRep (t : FrobeniusSchurType) {G : Type*} [Group G] (n m : ℕ)
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) :
    Representation ℝ G (DMatrix t n m) where
  toFun g :=
    { toFun := fun M ↦ DMatrix.ofFn fun k i ↦ ∑ s : Fin n, ρ g k s * DMatrix.entry M s i
      map_add' := fun A B ↦ by
        ext k i
        simp only [DMatrix.entry_ofFn, DMatrix.entry_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r M ↦ by
        ext k i
        simp only [DMatrix.entry_ofFn, DMatrix.entry_smul, mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  map_one' := by
    refine LinearMap.ext fun M ↦ ?_
    ext k i
    simp [map_one, Matrix.one_apply]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun M ↦ ?_
    ext k i
    change (∑ s, ρ (g₁ * g₂) k s * M.entry s i) =
      ∑ s, ρ g₁ k s * (∑ r, ρ g₂ s r * M.entry r i)
    simp only [map_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _

@[simp]
theorem leftMatrixMulRep_apply (t : FrobeniusSchurType) {G : Type*} [Group G] (n m : ℕ)
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier) (g : G) (M : DMatrix t n m)
    (k : Fin n) (i : Fin m) :
    DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i = ∑ s : Fin n, ρ g k s * DMatrix.entry M s i :=
  rfl

/-- Left multiplication by a $D$-unitary matrix representation is an orthogonal representation on
`DMatrix t n m`. -/
theorem isOrthogonalRep_leftMatrixMulRep_of_isDUnitary (t : FrobeniusSchurType) {G : Type*}
    [Group G] (n m : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (hU : ∀ g : G, IsDUnitary t (ρ g)) :
    IsOrthogonalRep (leftMatrixMulRep t n m ρ) := by
  intro g A B
  rw [DMatrix.inner_eq_sum, DMatrix.inner_eq_sum, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol := isOrthogonalRep_leftMulRep_of_isDUnitary t ρ hU g
    (WithLp.toLp 2 fun k ↦ DMatrix.entry A k i)
    (WithLp.toLp 2 fun k ↦ DMatrix.entry B k i)
  simpa [PiLp.inner_apply, leftMulRep_apply] using hcol

/-! ### 2. Column Projection $\pi_{n, m}^D$ and Stiefel-to-Unitary Extension -/

/-- Orthogonal projection
$\pi_{n, m}^D : \mathrm{Mat}_{n \times n}(D) \to \mathrm{Mat}_{n \times m}(D)$
onto the first $m$ columns ($m \le n$). -/
def projFirstCols (t : FrobeniusSchurType) {n m : ℕ} (hm : m ≤ n) :
    DMatrix t n n →ₗ[ℝ] DMatrix t n m where
  toFun U := DMatrix.ofFn fun k i ↦ DMatrix.entry U k ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem projFirstCols_apply (t : FrobeniusSchurType) {n m : ℕ} (hm : m ≤ n)
    (U : DMatrix t n n) (k : Fin n) (i : Fin m) :
    DMatrix.entry (projFirstCols t hm U) k i =
      DMatrix.entry U k ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ :=
  rfl

/-- The column projection $\pi_{n, m}^D$ is $G$-equivariant for left matrix multiplication. -/
theorem projFirstCols_leftMatrixMulRep (t : FrobeniusSchurType) {G : Type*} [Group G]
    {n m : ℕ} (hm : m ≤ n) (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (g : G) (U : DMatrix t n n) :
    projFirstCols t hm (leftMatrixMulRep t n n ρ g U) =
      leftMatrixMulRep t n m ρ g (projFirstCols t hm U) :=
  rfl

private lemma exists_dOrthogonal_unit_vector (t : FrobeniusSchurType) {n k : ℕ} (hk : k < n)
    (u : Fin k → Fin n → t.Carrier) :
    ∃ w : Fin n → t.Carrier,
      dInner t w w = 1 ∧ ∀ j : Fin k, dInner t (u j) w = 0 := by
  classical
  let S : Submodule ℝ (WithLp 2 (Fin n → t.Carrier)) :=
    Submodule.span ℝ (Set.range fun p : Fin k × Fin t.dim ↦
      WithLp.toLp 2 fun s ↦ u p.1 s * star (t.stdBasis p.2))
  have hfin_S : Module.finrank ℝ S ≤ k * t.dim := by
    calc Module.finrank ℝ S
        ≤ (Set.range fun p : Fin k × Fin t.dim ↦
            WithLp.toLp 2 fun s ↦ u p.1 s * star (t.stdBasis p.2)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin k × Fin t.dim) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = k * t.dim := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hfin_V : Module.finrank ℝ (WithLp 2 (Fin n → t.Carrier)) = n * t.dim := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin n → t.Carrier)),
      Module.finrank_pi_fintype ℝ]
    simp only [t.finrank_carrier, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hlt : Module.finrank ℝ S < Module.finrank ℝ (WithLp 2 (Fin n → t.Carrier)) := by
    rw [hfin_V]
    exact lt_of_le_of_lt hfin_S (Nat.mul_lt_mul_of_pos_right hk t.dim_pos)
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have horth_ne_bot : Sᗮ ≠ ⊥ := mt S.orthogonal_eq_bot_iff.mp hne_top
  obtain ⟨zLp, hz_mem, hz_ne⟩ := (Submodule.ne_bot_iff _).mp horth_ne_bot
  let z : Fin n → t.Carrier := zLp.ofLp
  have hd_orth_left : ∀ j : Fin k, dInner t z (u j) = 0 := by
    intro j
    rw [eq_sum_realCoord_smul_stdBasis t (dInner t z (u j))]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hmem : (WithLp.toLp 2 fun s ↦ u j s * star (t.stdBasis a)) ∈ S :=
      Submodule.subset_span ⟨(j, a), rfl⟩
    have h0 := (Submodule.mem_orthogonal S zLp).mp hz_mem _ hmem
    have hcoord : realCoord t a (dInner t z (u j)) =
        ⟪(WithLp.toLp 2 fun s ↦ u j s * star (t.stdBasis a)), zLp⟫_ℝ := by
      rw [PiLp.inner_apply, realCoord_def, dInner_def, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [FrobeniusSchurType.inner_carrier_eq_rePart t, star_mul, star_star, mul_assoc,
        ← t.rePart_star (t.stdBasis a * (star (u j s) * z s)), star_mul, star_mul,
        star_star, t.rePart_mul_comm (star (z s) * u j s) (star (t.stdBasis a))]
    rw [hcoord, h0, zero_smul]
  have hd_orth : ∀ j : Fin k, dInner t (u j) z = 0 := by
    intro j
    rw [← star_dInner, hd_orth_left j, star_zero]
  have hre_pos : 0 < t.rePart (dInner t z z) := by
    have hge := rePart_dInner_self_nonneg t z
    refine lt_of_le_of_ne hge (fun heq ↦ hz_ne ?_)
    have hsum0 : ∑ s : Fin n, ⟪z s, z s⟫_ℝ = 0 := by
      rw [← rePart_dInner_eq_inner, ← heq]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ real_inner_self_nonneg).mp hsum0
    apply WithLp.ofLp_injective 2
    ext s
    exact inner_self_eq_zero.mp (hall s (Finset.mem_univ s))
  let r : ℝ := (Real.sqrt (t.rePart (dInner t z z)))⁻¹
  refine ⟨r • z, ?_, ?_⟩
  · rw [dInner_smul_left, dInner_smul_right, smul_smul, ← sq]
    have hsq : r ^ 2 = (t.rePart (dInner t z z))⁻¹ := by
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt hre_pos.le]
    rw [hsq]
    have hd_real : dInner t z z = algebraMap ℝ t.Carrier (t.rePart (dInner t z z)) := by
      conv_lhs => rw [eq_sum_realCoord_smul_stdBasis t (dInner t z z)]
      rw [Finset.sum_eq_single ⟨0, t.dim_pos⟩]
      · rw [realCoord_def, t.stdBasis_zero, star_one, one_mul, Algebra.algebraMap_eq_smul_one]
      · intro a _ ha0
        have him : realCoord t a (dInner t z z) = 0 := by
          have hstar := congrArg (realCoord t a) (star_dInner t z z)
          have hsign : star (dInner t z z) =
              ∑ b : Fin t.dim, (realCoord t b (dInner t z z) *
                (if b.1 = 0 then (1 : ℝ) else -1)) • t.stdBasis b := by
            conv_lhs => arg 1; rw [eq_sum_realCoord_smul_stdBasis t (dInner t z z)]
            rw [star_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [star_smul, star_trivial, t.star_stdBasis]
            by_cases hb : b.1 = 0
            · simp [hb]
            · simp [hb, neg_smul]
          have hcoord_star : realCoord t a (star (dInner t z z)) =
              realCoord t a (dInner t z z) * (if a.1 = 0 then (1 : ℝ) else -1) := by
            rw [hsign, realCoord_def, Finset.mul_sum, map_sum, Finset.sum_eq_single a]
            · by_cases ha : a.1 = 0
              · simp only [ha, ↓reduceIte, mul_one, mul_smul_comm, map_smul, smul_eq_mul,
                  ← realCoord_def, realCoord_stdBasis]
              · simp only [ha, ↓reduceIte, mul_neg, mul_one, neg_smul, mul_neg, map_neg,
                  mul_smul_comm, map_smul, smul_eq_mul, ← realCoord_def, realCoord_stdBasis]
            · intro b _ hba
              by_cases hb : b.1 = 0
              · simp only [hb, ↓reduceIte, mul_one, mul_smul_comm, map_smul, smul_eq_mul,
                  ← realCoord_def, realCoord_stdBasis, ite_eq_right (Ne.symm hba), mul_zero]
              · simp only [hb, ↓reduceIte, mul_neg, mul_one, neg_smul, mul_neg, map_neg,
                  mul_smul_comm, map_smul, smul_eq_mul, ← realCoord_def, realCoord_stdBasis,
                  ite_eq_right (Ne.symm hba), mul_zero, neg_zero]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have ha_ne0 : a.1 ≠ 0 := fun h ↦ ha0 (Fin.ext h)
          simp [hcoord_star, ha_ne0] at hstar
          linarith
        rw [him, zero_smul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    conv_lhs => arg 2; rw [hd_real, Algebra.algebraMap_eq_smul_one]
    rw [smul_smul, inv_mul_cancel₀ hre_pos.ne', one_smul]
  · intro j
    rw [dInner_smul_right, hd_orth j, smul_zero]

private lemma exists_isDUnitary_extending_aux (t : FrobeniusSchurType) (n : ℕ) :
    ∀ (d : ℕ) (m : ℕ) (hmd : m + d = n) (W : Matrix (Fin n) (Fin m) t.Carrier),
      Wᴴ * W = 1 →
      ∃ U : Matrix (Fin n) (Fin n) t.Carrier,
        IsDUnitary t U ∧
        ∀ (k : Fin n) (i : Fin m), U k ⟨i.1, by omega⟩ = W k i := by
  intro d
  induction d with
  | zero =>
    intro m hmd W hW
    subst hmd
    refine ⟨W, hW, fun k i ↦ rfl⟩
  | succ d ih =>
    intro m hmd W hW
    have hm_lt : m < n := by omega
    have hcols : ∀ j k : Fin m,
        dInner t (fun s ↦ W s j) (fun s ↦ W s k) = if j = k then 1 else 0 := by
      intro j k
      have hjk := congrFun (congrFun hW j) k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dInner_def] using hjk
    obtain ⟨w, hw_norm, hw_orth⟩ :=
      exists_dOrthogonal_unit_vector t hm_lt (fun j s ↦ W s j)
    let W' : Matrix (Fin n) (Fin (m + 1)) t.Carrier :=
      fun s i ↦ if hi : i.1 < m then W s ⟨i.1, hi⟩ else w s
    have hW' : W'ᴴ * W' = 1 := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      change dInner t (fun s ↦ W' s j) (fun s ↦ W' s k) = if j = k then 1 else 0
      by_cases hj : j.1 < m <;> by_cases hk : k.1 < m
      · have heq : (j = k) ↔ ((⟨j.1, hj⟩ : Fin m) = ⟨k.1, hk⟩) := by
          simp only [Fin.ext_iff]
        simp only [W', dite_eq_left hj, dite_eq_left hk, hcols ⟨j.1, hj⟩ ⟨k.1, hk⟩]
        by_cases hjk : j = k
        · have hjk' : (⟨j.1, hj⟩ : Fin m) = ⟨k.1, hk⟩ := heq.mp hjk
          simp only [hjk, ↓reduceIte]
        · have hjk' : (⟨j.1, hj⟩ : Fin m) ≠ ⟨k.1, hk⟩ := fun h ↦ hjk (heq.mpr h)
          rw [ite_eq_right hjk', ite_eq_right hjk]
      · have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        simp only [W', dite_eq_left hj, dite_eq_right hk, hw_orth ⟨j.1, hj⟩,
          ite_eq_right (fun h ↦ absurd h hjk)]
      · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
        have horth' : dInner t w (fun s ↦ W s ⟨k.1, hk⟩) = 0 := by
          rw [← star_dInner, hw_orth ⟨k.1, hk⟩, star_zero]
        simp only [W', dite_eq_right hj, dite_eq_left hk, horth',
          ite_eq_right (fun h ↦ absurd h hjk)]
      · have hj_eq : j.1 = m := by omega
        have hk_eq : k.1 = m := by omega
        have hjk : j = k := Fin.ext (hj_eq.trans hk_eq.symm)
        have hw'j : (fun s ↦ W' s j) = w := funext fun s ↦ dite_eq_right hj
        have hw'k : (fun s ↦ W' s k) = w := funext fun s ↦ dite_eq_right hk
        rw [hw'j, hw'k, hw_norm, ite_eq_left hjk]
    obtain ⟨U, hU, hU_ext⟩ := ih (m + 1) (by omega) W' hW'
    refine ⟨U, hU, fun s i ↦ ?_⟩
    have hi_lt : i.1 < m := i.2
    have h1 := hU_ext s ⟨i.1, Nat.lt_succ_of_lt hi_lt⟩
    simpa [W', dite_eq_left hi_lt] using h1

/-- **Stiefel-to-unitary extension over $D \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$**: any
$W \in \mathrm{Mat}_{n \times m}(D)$ ($m \le n$) satisfying $\overline{W}^\top W = I_m$ extends to a
$D$-unitary matrix $U \in \mathrm{O}_D(n)$ whose first $m$ columns equal $W$. -/
theorem exists_isDUnitary_of_conjTranspose_mul_eq_one (t : FrobeniusSchurType) {n m : ℕ}
    (hm : m ≤ n) (W : Matrix (Fin n) (Fin m) t.Carrier) (hW : Wᴴ * W = 1) :
    ∃ U : Matrix (Fin n) (Fin n) t.Carrier,
      IsDUnitary t U ∧ projFirstCols t hm (DMatrix.ofMatrix U) = DMatrix.ofMatrix W := by
  obtain ⟨U, hU, hU_ext⟩ := exists_isDUnitary_extending_aux t n (n - m) m (by omega) W hW
  refine ⟨U, hU, ?_⟩
  ext k i
  exact hU_ext k i

/-! ### 3. Theorem 3.6: Characterization of Spherical 2-Designs in Isotypic Components -/

private lemma quat_sum_partialConj_entries (u v : Quaternion ℝ)
    (Y : Fin FrobeniusSchurType.quat.dim) :
    ∑ X : Fin FrobeniusSchurType.quat.dim,
      (FrobeniusSchurType.quat.stdBasis X * u) *
        star (FrobeniusSchurType.quat.partialConj Y (FrobeniusSchurType.quat.stdBasis X * v)) =
      ((FrobeniusSchurType.quat.dim : ℝ) * realCoord .quat Y (star v * u)) •
        FrobeniusSchurType.quat.stdBasis Y := by
  have : StarModule ℝ FrobeniusSchurType.quat.Carrier :=
    FrobeniusSchurType.instStarModuleCarrier .quat
  have hsmul : ∀ (c : ℝ) (z : Quaternion ℝ),
      FrobeniusSchurType.quat.partialConj Y (c • z) =
        c • FrobeniusSchurType.quat.partialConj Y z :=
    fun c z ↦ by rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  conv_lhs =>
    rw [eq_sum_realCoord_smul_stdBasis .quat u, eq_sum_realCoord_smul_stdBasis .quat v]
  have hterm : ∀ X : Fin FrobeniusSchurType.quat.dim,
      (FrobeniusSchurType.quat.stdBasis X *
        ∑ W : Fin FrobeniusSchurType.quat.dim,
          realCoord .quat W u • FrobeniusSchurType.quat.stdBasis W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.quat.stdBasis X *
            ∑ Z : Fin FrobeniusSchurType.quat.dim,
              realCoord .quat Z v • FrobeniusSchurType.quat.stdBasis Z)) =
      ∑ W : Fin FrobeniusSchurType.quat.dim, ∑ Z : Fin FrobeniusSchurType.quat.dim,
        (realCoord .quat W u * realCoord .quat Z v) •
          ((FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis W) *
            star (FrobeniusSchurType.quat.partialConj Y
              (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis Z))) := by
    intro X
    simp only [Finset.mul_sum]
    rw [map_sum]
    simp only [star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, hsmul, star_smul, star_trivial,
      mul_smul_comm, smul_smul]
  have hlin : realCoord .quat Y (star v * u) =
      ∑ W' : Fin FrobeniusSchurType.quat.dim, ∑ Z' : Fin FrobeniusSchurType.quat.dim,
        (realCoord .quat W' u * realCoord .quat Z' v) *
          realCoord .quat Y
            (star (FrobeniusSchurType.quat.stdBasis Z') * FrobeniusSchurType.quat.stdBasis W') := by
    conv_lhs =>
      rw [eq_sum_realCoord_smul_stdBasis .quat u, eq_sum_realCoord_smul_stdBasis .quat v]
    rw [realCoord_def, star_sum, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun W' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, map_sum]
    have hlin_term : ∀ (c : ℝ) (z : Quaternion ℝ),
        realCoord .quat Y (c • z) = c * realCoord .quat Y z := fun c z ↦ by
      rw [realCoord_def, mul_smul_comm, map_smul, smul_eq_mul, ← realCoord_def]
    refine Finset.sum_congr rfl fun Z' _ ↦ ?_
    rw [star_smul, star_trivial (realCoord .quat W' v), smul_mul_assoc, mul_smul_comm,
      map_smul, smul_eq_mul, ← realCoord_def, mul_smul_comm, hlin_term]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm, hlin, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [← Finset.smul_sum]
  have hbasis4 : ∑ X : Fin FrobeniusSchurType.quat.dim,
      (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis W) *
        star (FrobeniusSchurType.quat.partialConj Y
          (FrobeniusSchurType.quat.stdBasis X * FrobeniusSchurType.quat.stdBasis Z)) =
      ((FrobeniusSchurType.quat.dim : ℝ) *
        realCoord .quat Y
          (star (FrobeniusSchurType.quat.stdBasis Z) * FrobeniusSchurType.quat.stdBasis W)) •
        FrobeniusSchurType.quat.stdBasis Y :=
    quat_partialConj_basis_sum W Z Y
  rw [hbasis4, smul_smul]
  congr 1; ring

private lemma master_dInner_leftMatrixMulRep (t : FrobeniusSchurType) {G : Type*} [Group G]
    [Fintype G] {n m : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hend : ∀ f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier),
      (∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) →
      ∃ lam : t.Carrier, f = rightMulLinearLp t n lam)
    (M : DMatrix t n m) (k l : Fin n) (i j : Fin m) (Y : Fin t.dim) :
    groupDInner t
        (fun g ↦ DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i)
        (fun g ↦ t.partialConj Y (DMatrix.entry (leftMatrixMulRep t n m ρ g M) l j)) =
      ((n * t.dim : ℕ) : ℝ)⁻¹ •
        if k = l then
          ∑ s : Fin n, ∑ X : Fin t.dim,
            (t.stdBasis X * DMatrix.entry M s i) *
              star (t.partialConj Y (t.stdBasis X * DMatrix.entry M s j))
        else 0 := by
  have hsmul : ∀ (c : ℝ) (z : t.Carrier), t.partialConj Y (c • z) = c • t.partialConj Y z :=
    fun c z ↦ by rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  have hpt : ∀ g : G,
      DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i *
          star (t.partialConj Y (DMatrix.entry (leftMatrixMulRep t n m ρ g M) l j)) =
        ∑ s : Fin n, ∑ r : Fin n, ∑ X : Fin t.dim, ∑ X' : Fin t.dim,
          (matrixRealCoeff t ρ k s X g * matrixRealCoeff t ρ l r X' g) •
            ((t.stdBasis X * DMatrix.entry M s i) *
              star (t.partialConj Y (t.stdBasis X' * DMatrix.entry M r j))) := by
    intro g
    simp only [leftMatrixMulRep_apply]
    simp_rw [matrix_entry_eq_sum_matrixRealCoeff t ρ]
    simp_rw [Finset.sum_mul, map_sum, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun X _ ↦
      Finset.sum_congr rfl fun X' _ ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hsmul, star_smul, star_trivial,
      mul_smul_comm, smul_smul]
  rw [groupDInner_def]
  simp_rw [hpt]
  rw [Finset.sum_comm, Finset.smul_sum]
  have hsum_s : ∀ s : Fin n,
      (Fintype.card G : ℝ)⁻¹ •
        ∑ g : G, ∑ r : Fin n, ∑ X : Fin t.dim, ∑ X' : Fin t.dim,
          (matrixRealCoeff t ρ k s X g * matrixRealCoeff t ρ l r X' g) •
            ((t.stdBasis X * DMatrix.entry M s i) *
              star (t.partialConj Y (t.stdBasis X' * DMatrix.entry M r j))) =
      ((n * t.dim : ℕ) : ℝ)⁻¹ •
        if k = l then
          ∑ X : Fin t.dim,
            (t.stdBasis X * DMatrix.entry M s i) *
              star (t.partialConj Y (t.stdBasis X * DMatrix.entry M s j))
        else 0 := by
    intro s
    rw [Finset.sum_comm, Finset.smul_sum, Finset.sum_eq_single s]
    · rw [Finset.sum_comm, Finset.smul_sum]
      have hsum_X : ∀ X : Fin t.dim,
          (Fintype.card G : ℝ)⁻¹ •
            ∑ g : G, ∑ X' : Fin t.dim,
              (matrixRealCoeff t ρ k s X g * matrixRealCoeff t ρ l s X' g) •
                ((t.stdBasis X * DMatrix.entry M s i) *
                  star (t.partialConj Y (t.stdBasis X' * DMatrix.entry M s j))) =
          ((n * t.dim : ℕ) : ℝ)⁻¹ •
            if k = l then
              (t.stdBasis X * DMatrix.entry M s i) *
                star (t.partialConj Y (t.stdBasis X * DMatrix.entry M s j))
            else 0 := by
        intro X
        rw [Finset.sum_comm, Finset.smul_sum, Finset.sum_eq_single X]
        · rw [← Finset.sum_smul, smul_smul, ← groupRealInner_def,
            real_schur_orthogonality t ρ horth hend k l s s X X]
          by_cases hkl : k = l
          · simp only [hkl, and_self, ↓reduceIte]
          · simp only [hkl, false_and, ↓reduceIte, zero_smul, smul_zero]
        · intro X' _ hX'X
          rw [← Finset.sum_smul, smul_smul, ← groupRealInner_def,
            real_schur_orthogonality t ρ horth hend k l s s X X']
          rw [ite_eq_right (fun h ↦ hX'X h.2.2.symm), zero_smul]
        · intro hX; exact absurd (Finset.mem_univ X) hX
      simp_rw [hsum_X, ← Finset.smul_sum]
      by_cases hkl : k = l
      · simp only [hkl, ↓reduceIte]
      · simp only [hkl, ↓reduceIte, Finset.sum_const_zero, smul_zero]
    · intro r _ hrs
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_eq_zero fun X _ ↦ ?_
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_eq_zero fun X' _ ↦ ?_
      rw [← Finset.sum_smul, smul_smul, ← groupRealInner_def,
        real_schur_orthogonality t ρ horth hend k l s r X X']
      rw [ite_eq_right (fun h ↦ hrs h.2.1.symm), zero_smul]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  simp_rw [hsum_s, ← Finset.smul_sum]
  by_cases hkl : k = l
  · simp only [hkl, ↓reduceIte]
  · simp only [hkl, ↓reduceIte, Finset.sum_const_zero, smul_zero]

/-- **Spherical 2-Designs in Isotypic Components**: let $M \in \mathrm{Mat}_{n \times m}(D)$
have Frobenius norm $\|M\|_F = 1$ ($n, m > 0$), and let $G$ act by left multiplication via an
irreducible orthogonal $D$-representation $\rho$ with $\mathrm{End}_G(D^n) \cong D^{\mathrm{op}}$
and no nonzero fixed vectors. Then the orbit
$GM \subset \mathrm{Mat}_{n \times m}(D) \cong \mathbb{R}^{nmd}$
forms a spherical 2-design if and only if
$$\overline{M}^\top M = \frac{1}{m} I_m.$$ -/
theorem isotypic_isOrbitTwoDesign_iff (t : FrobeniusSchurType) {G : Type*} [Group G] [Fintype G]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hend : ∀ f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier),
      (∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) →
      ∃ lam : t.Carrier, f = rightMulLinearLp t n lam)
    (hnotriv : ∀ v : WithLp 2 (Fin n → t.Carrier), (∀ g : G, leftMulRep t ρ g v = v) → v = 0)
    (M : DMatrix t n m) (_hM_norm : ‖M‖ = 1) :
    IsOrbitTwoDesign (leftMatrixMulRep t n m ρ) M ↔
      (DMatrix.toMatrix M)ᴴ * DMatrix.toMatrix M =
        ((m : ℝ)⁻¹) • (1 : Matrix (Fin m) (Fin m) t.Carrier) := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd_ne : (t.dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.dim_ne_zero
  have h1des : IsOrbitOneDesign (leftMatrixMulRep t n m ρ) M := by
    rw [isOrbitOneDesign_iff]
    ext k i
    simp only [DMatrix.entry_sum, DMatrix.entry_zero]
    let col : WithLp 2 (Fin n → t.Carrier) := WithLp.toLp 2 fun s ↦ DMatrix.entry M s i
    have hcol : IsOrbitOneDesign (leftMulRep t ρ) col := by
      by_cases hzero : col = 0
      · rw [isOrbitOneDesign_iff, hzero]; simp
      · let c := ‖col‖
        have hc_pos : 0 < c := norm_pos_iff.mpr hzero
        have hu : ‖c⁻¹ • col‖ = 1 := norm_smul_inv_norm hzero
        have h1u := (forall_unit_isOrbitOneDesign_iff_no_trivial (leftMulRep t ρ)).mpr hnotriv
          (c⁻¹ • col) hu
        rw [isOrbitOneDesign_iff] at h1u ⊢
        simp_rw [map_smul, ← Finset.smul_sum, smul_eq_zero] at h1u
        exact h1u.resolve_left (inv_ne_zero hc_pos.ne')
    have hk := congrFun (congrArg WithLp.ofLp ((isOrbitOneDesign_iff _ _).mp hcol)) k
    simpa [WithLp.ofLp_sum, leftMulRep_apply, col] using hk
  let f : Fin n × Fin m → G → t.Carrier :=
    fun p g ↦ Real.sqrt ((n * m : ℕ) : ℝ) • DMatrix.entry (leftMatrixMulRep t n m ρ g M) p.1 p.2
  have h2_iff_real : IsOrbitTwoDesign (leftMatrixMulRep t n m ρ) M ↔
      ∀ (α β : Fin n × Fin m) (a b : Fin t.dim),
        groupRealInner (fun g ↦ realCoord t a (f α g)) (fun g ↦ realCoord t b (f β g)) =
          if α = β ∧ a = b then (t.dim : ℝ)⁻¹ else 0 := by
    rw [isOrbitTwoDesign_iff_inner]
    refine ⟨fun ⟨_, h2⟩ α β a b ↦ ?_, fun hreal ↦ ⟨(isOrbitOneDesign_iff _ _).mp h1des, ?_⟩⟩
    · have hbasis := h2 (DMatrix.stdBasisVec t n m α.1 α.2 a) (DMatrix.stdBasisVec t n m β.1 β.2 b)
      simp only [DMatrix.inner_stdBasisVec, DMatrix.finrank_eq] at hbasis
      have hcoord : ∀ (p : Fin n × Fin m) (c : Fin t.dim) (g : G),
          realCoord t c (f p g) =
            Real.sqrt ((n * m : ℕ) : ℝ) *
              realCoord t c (DMatrix.entry (leftMatrixMulRep t n m ρ g M) p.1 p.2) :=
        fun p c g ↦ by simp [f, realCoord_def]
      simp_rw [hcoord, groupRealInner_def]
      have hpull : (Fintype.card G : ℝ)⁻¹ *
          ∑ g : G,
            (Real.sqrt ((n * m : ℕ) : ℝ) *
                realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2)) *
              (Real.sqrt ((n * m : ℕ) : ℝ) *
                realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) =
          ((n * m : ℕ) : ℝ) *
            ((Fintype.card G : ℝ)⁻¹ *
              ∑ g : G,
                realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2) *
                  realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) := by
        have hterm : ∀ g : G,
            (Real.sqrt ((n * m : ℕ) : ℝ) *
                realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2)) *
              (Real.sqrt ((n * m : ℕ) : ℝ) *
                realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) =
            ((n * m : ℕ) : ℝ) *
              (realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2) *
                realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) := fun g ↦ by
          have hsq : Real.sqrt ((n * m : ℕ) : ℝ) * Real.sqrt ((n * m : ℕ) : ℝ) =
              ((n * m : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc _ = (Real.sqrt ((n * m : ℕ) : ℝ) * Real.sqrt ((n * m : ℕ) : ℝ)) *
              (realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2) *
                realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) := by ring
            _ = _ := by rw [hsq]
        simp_rw [hterm, ← Finset.mul_sum]; ring
      rw [hpull, hbasis]
      have hstd_coord :
          realCoord t a ((DMatrix.stdBasisVec t n m β.1 β.2 b).entry α.1 α.2) =
            if α = β ∧ a = b then 1 else 0 := by
        rw [DMatrix.stdBasisVec]
        by_cases hαβ : α = β
        · subst hαβ
          simp only [DMatrix.entry_ofFn, and_self, ↓reduceIte, realCoord_stdBasis, true_and]
        · have hnot : ¬(α.1 = β.1 ∧ α.2 = β.2) := fun ⟨h1, h2⟩ ↦ hαβ (Prod.ext h1 h2)
          simp [hnot, hαβ, realCoord_def]
      rw [hstd_coord]
      by_cases hcond : α = β ∧ a = b
      · simp only [hcond, ↓reduceIte, and_self, Nat.cast_mul, mul_inv]
        field_simp [hn_ne, hm_ne, hd_ne]
      · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, mul_zero]
    · intro u w
      have hbasis : ∀ (α β : Fin n × Fin m) (a b : Fin t.dim),
          (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G,
              ⟪DMatrix.stdBasisVec t n m α.1 α.2 a, leftMatrixMulRep t n m ρ g M⟫_ℝ *
                ⟪DMatrix.stdBasisVec t n m β.1 β.2 b, leftMatrixMulRep t n m ρ g M⟫_ℝ =
            ((n * m * t.dim : ℕ) : ℝ)⁻¹ *
              ⟪DMatrix.stdBasisVec t n m α.1 α.2 a, DMatrix.stdBasisVec t n m β.1 β.2 b⟫_ℝ := by
        intro α β a b
        have hr := hreal α β a b
        have hcoord : ∀ (p : Fin n × Fin m) (c : Fin t.dim) (g : G),
            realCoord t c (f p g) =
              Real.sqrt ((n * m : ℕ) : ℝ) *
                realCoord t c (DMatrix.entry (leftMatrixMulRep t n m ρ g M) p.1 p.2) :=
          fun p c g ↦ by simp [f, realCoord_def]
        simp_rw [hcoord, groupRealInner_def] at hr
        have hpull : (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G,
              (Real.sqrt ((n * m : ℕ) : ℝ) *
                  realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2)) *
                (Real.sqrt ((n * m : ℕ) : ℝ) *
                  realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) =
            ((n * m : ℕ) : ℝ) *
              ((Fintype.card G : ℝ)⁻¹ *
                ∑ g : G,
                  realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2) *
                    realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) := by
          have hterm : ∀ g : G,
              (Real.sqrt ((n * m : ℕ) : ℝ) *
                  realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2)) *
                (Real.sqrt ((n * m : ℕ) : ℝ) *
                  realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) =
              ((n * m : ℕ) : ℝ) *
                (realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2) *
                  realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) :=
            fun g ↦ by
            have hsq : Real.sqrt ((n * m : ℕ) : ℝ) * Real.sqrt ((n * m : ℕ) : ℝ) =
                ((n * m : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
            calc _ = (Real.sqrt ((n * m : ℕ) : ℝ) * Real.sqrt ((n * m : ℕ) : ℝ)) *
                (realCoord t a (DMatrix.entry (leftMatrixMulRep t n m ρ g M) α.1 α.2) *
                  realCoord t b (DMatrix.entry (leftMatrixMulRep t n m ρ g M) β.1 β.2)) := by ring
              _ = _ := by rw [hsq]
          simp_rw [hterm, ← Finset.mul_sum]
          ring
        rw [hpull] at hr
        have hstd_inner :
            ⟪DMatrix.stdBasisVec t n m α.1 α.2 a, DMatrix.stdBasisVec t n m β.1 β.2 b⟫_ℝ =
              if α = β ∧ a = b then 1 else 0 := by
          rw [DMatrix.inner_stdBasisVec, DMatrix.stdBasisVec]
          by_cases hαβ : α = β
          · subst hαβ
            simp only [DMatrix.entry_ofFn, and_self, ↓reduceIte, realCoord_stdBasis, true_and]
          · have hnot : ¬(α.1 = β.1 ∧ α.2 = β.2) := fun ⟨h1, h2⟩ ↦ hαβ (Prod.ext h1 h2)
            simp [hnot, hαβ, realCoord_def]
        rw [hstd_inner]
        have hnm_ne : ((n * m : ℕ) : ℝ) ≠ 0 := by
          rw [Nat.cast_mul]; exact mul_ne_zero hn_ne hm_ne
        have hdiv := congrArg (((n * m : ℕ) : ℝ)⁻¹ * ·) hr
        rw [← mul_assoc, inv_mul_cancel₀ hnm_ne, one_mul] at hdiv
        simp_rw [DMatrix.inner_stdBasisVec]
        rw [hdiv]
        by_cases hcond : α = β ∧ a = b
        · simp only [hcond, ↓reduceIte, and_self, Nat.cast_mul, mul_inv, mul_one]
        · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, mul_zero]
      rw [DMatrix.finrank_eq]
      conv_lhs =>
        rw [DMatrix.eq_sum_stdBasisVec t n m u, DMatrix.eq_sum_stdBasisVec t n m w]
      conv_rhs =>
        rw [DMatrix.eq_sum_stdBasisVec t n m u, DMatrix.eq_sum_stdBasisVec t n m w]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hpull :
          ∑ g : G,
            (Fintype.card G : ℝ)⁻¹ *
              (realCoord t a (DMatrix.entry u k i) *
                ⟪DMatrix.stdBasisVec t n m k i a, leftMatrixMulRep t n m ρ g M⟫_ℝ *
              (realCoord t b (DMatrix.entry w l j) *
                ⟪DMatrix.stdBasisVec t n m l j b, leftMatrixMulRep t n m ρ g M⟫_ℝ)) =
          realCoord t a (DMatrix.entry u k i) * realCoord t b (DMatrix.entry w l j) *
            ((Fintype.card G : ℝ)⁻¹ *
              ∑ g : G,
                ⟪DMatrix.stdBasisVec t n m k i a, leftMatrixMulRep t n m ρ g M⟫_ℝ *
                  ⟪DMatrix.stdBasisVec t n m l j b, leftMatrixMulRep t n m ρ g M⟫_ℝ) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hpull, hbasis (k, i) (l, j) a b]
      ring
  have h2_iff_d : IsOrbitTwoDesign (leftMatrixMulRep t n m ρ) M ↔
      ∀ (k l : Fin n) (i j : Fin m) (Y : Fin t.dim),
        groupDInner t
            (fun g ↦ DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i)
            (fun g ↦ t.partialConj Y (DMatrix.entry (leftMatrixMulRep t n m ρ g M) l j)) =
          if k = l ∧ i = j ∧ Y.1 = 0 then algebraMap ℝ t.Carrier (((n * m : ℕ) : ℝ)⁻¹) else 0 := by
    rw [h2_iff_real, dOrthogonal_iff_realCoord_orthonormal t f]
    have hscale : ∀ (k l : Fin n) (i j : Fin m) (Y : Fin t.dim),
        groupDInner t (f (k, i)) (fun g ↦ t.partialConj Y (f (l, j) g)) =
          ((n * m : ℕ) : ℝ) •
            groupDInner t
              (fun g ↦ DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i)
              (fun g ↦ t.partialConj Y (DMatrix.entry (leftMatrixMulRep t n m ρ g M) l j)) := by
      intro k l i j Y
      simp only [groupDInner_def, f]
      have hsmul : ∀ (c : ℝ) (z : t.Carrier), t.partialConj Y (c • z) = c • t.partialConj Y z :=
        fun c z ↦ by rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
      have hterm : ∀ g : G,
          (Real.sqrt ((n * m : ℕ) : ℝ) • DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i) *
            star (t.partialConj Y
              (Real.sqrt ((n * m : ℕ) : ℝ) •
                DMatrix.entry (leftMatrixMulRep t n m ρ g M) l j)) =
          ((n * m : ℕ) : ℝ) •
            (DMatrix.entry (leftMatrixMulRep t n m ρ g M) k i *
              star (t.partialConj Y
                (DMatrix.entry (leftMatrixMulRep t n m ρ g M) l j))) := fun g ↦ by
        rw [hsmul, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      simp_rw [hterm, ← Finset.smul_sum, smul_smul]
      congr 1
      ring
    have hnm_ne : ((n * m : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_mul]; exact mul_ne_zero hn_ne hm_ne
    refine ⟨fun hd k l i j Y ↦ ?_, fun hd α β Y ↦ ?_⟩
    · have h0 := hd (k, i) (l, j) Y
      rw [hscale] at h0
      have h1 := congrArg (((n * m : ℕ) : ℝ)⁻¹ • ·) h0
      rw [smul_smul, inv_mul_cancel₀ hnm_ne, one_smul] at h1
      rw [h1]
      by_cases hkl : k = l <;> by_cases hij : i = j <;> by_cases hY : Y.1 = 0
      · subst hkl; subst hij; simp [hY, Algebra.algebraMap_eq_smul_one]
      all_goals simp [hkl, hij, hY]
    · rw [hscale]
      have h0 := hd α.1 β.1 α.2 β.2 Y; rw [h0]
      by_cases hkl : α.1 = β.1 <;> by_cases hij : α.2 = β.2 <;> by_cases hY : Y.1 = 0
      · have heq : α = β := Prod.ext hkl hij
        simp only [hY, heq, ↓reduceIte, and_self, Algebra.algebraMap_eq_smul_one,
          smul_smul, mul_inv_cancel₀ hnm_ne, one_smul]
      · simp [hkl, hij, hY]
      all_goals
        have hneq : α ≠ β := fun h ↦ by simp [h] at hkl hij
        simp [hkl, hij, hY, hneq]
  rw [h2_iff_d]
  simp_rw [master_dInner_leftMatrixMulRep t ρ horth hend M]
  cases t with
  | real =>
    have hp : ∀ (Y : Fin FrobeniusSchurType.real.dim) (x : FrobeniusSchurType.real.Carrier),
        FrobeniusSchurType.real.partialConj Y x = x := fun _ _ ↦ rfl
    simp_rw [hp, star_trivial]
    conv_rhs => rw [← Matrix.ext_iff]
    have hsum_real : ∀ (a b : Fin m),
        (∑ x : Fin n, ∑ x_1 : Fin FrobeniusSchurType.real.dim,
          FrobeniusSchurType.real.stdBasis x_1 * DMatrix.entry M x a *
            (FrobeniusSchurType.real.stdBasis x_1 * DMatrix.entry M x b)) =
          ∑ x : Fin n, star (DMatrix.entry M x b) * DMatrix.entry M x a := by
      intro a b
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single ⟨0, FrobeniusSchurType.real.dim_pos⟩]
      · rw [FrobeniusSchurType.stdBasis_zero, one_mul, one_mul, star_trivial, mul_comm]
      · intro c _ hc
        exfalso; apply hc; ext; exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp c.2)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine ⟨fun h i j ↦ ?_, fun h k l i j Y ↦ ?_⟩
    · have h0 := h ⟨0, hn⟩ ⟨0, hn⟩ j i ⟨0, by decide⟩
      simp only [↓reduceIte, smul_eq_mul] at h0
      have hdim1 : ((n * FrobeniusSchurType.real.dim : ℕ) : ℝ) = (n : ℝ) := by
        have hd1 : FrobeniusSchurType.real.dim = 1 := rfl
        rw [hd1, mul_one]
      rw [hdim1, hsum_real] at h0
      have h1 := congrArg ((n : ℝ) * ·) h0
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [h1]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, and_self, Nat.cast_mul, mul_inv]
        change (n : ℝ) * ((n : ℝ)⁻¹ * (m : ℝ)⁻¹) = (m : ℝ)⁻¹ * 1
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    · by_cases hkl : k = l
      · subst hkl
        have hji := h j i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hji
        have hY0 : Y.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp Y.2)
        simp only [↓reduceIte]
        rw [hsum_real, hji]
        by_cases hij : i = j
        · subst hij
          simp only [hY0, ↓reduceIte, and_self, Nat.cast_mul, mul_inv, smul_eq_mul]
          have hd1 : (FrobeniusSchurType.real.dim : ℝ) = 1 := by norm_num
          rw [hd1]
          change ((n : ℝ)⁻¹ * 1⁻¹) * ((m : ℝ)⁻¹ * 1) = (n : ℝ)⁻¹ * (m : ℝ)⁻¹
          simp
        · have hji_ne : j ≠ i := Ne.symm hij
          simp [hij, hji_ne]
      · simp [hkl]
  | complex =>
    have hsum_C : ∀ (s : Fin n) (i j : Fin m) (Y : Fin FrobeniusSchurType.complex.dim),
        (∑ X : Fin FrobeniusSchurType.complex.dim,
          (FrobeniusSchurType.complex.stdBasis X * DMatrix.entry M s i) *
            star (FrobeniusSchurType.complex.partialConj Y
              (FrobeniusSchurType.complex.stdBasis X * DMatrix.entry M s j))) =
          if Y.1 = 0 then (2 : ℝ) • (star (DMatrix.entry M s j) * DMatrix.entry M s i) else 0 := by
      intro s i j Y
      have hcomm : ∀ X : Fin FrobeniusSchurType.complex.dim,
          (FrobeniusSchurType.complex.stdBasis X * DMatrix.entry M s i) *
            star (FrobeniusSchurType.complex.partialConj Y
              (FrobeniusSchurType.complex.stdBasis X * DMatrix.entry M s j)) =
          (FrobeniusSchurType.complex.stdBasis X *
            star (FrobeniusSchurType.complex.partialConj Y
              (FrobeniusSchurType.complex.stdBasis X))) *
            (star (FrobeniusSchurType.complex.partialConj Y (DMatrix.entry M s j)) *
              DMatrix.entry M s i) := fun X ↦ by
        rw [map_mul, star_mul]
        ring
      simp_rw [hcomm, ← Finset.sum_mul, sum_stdBasis_mul_star_partialConj .complex Y]
      by_cases hY : Y.1 = 0
      · have hY_eq : Y = ⟨0, FrobeniusSchurType.complex.dim_pos⟩ := Fin.ext hY
        simp only [hY_eq, ↓reduceIte, FrobeniusSchurType.partialConj_zero, AlgEquiv.coe_refl,
          id_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rfl
      · simp [hY]
    conv_rhs => rw [← Matrix.ext_iff]
    refine ⟨fun h i j ↦ ?_, fun h k l i j Y ↦ ?_⟩
    · have h0 := h ⟨0, hn⟩ ⟨0, hn⟩ j i ⟨0, by decide⟩
      simp_rw [hsum_C] at h0
      simp only [↓reduceIte, ← Finset.smul_sum, smul_smul] at h0
      have hcoeff : (((n * FrobeniusSchurType.complex.dim : ℕ) : ℝ)⁻¹ * 2) = (n : ℝ)⁻¹ := by
        change (((n * 2 : ℕ) : ℝ)⁻¹ * 2) = (n : ℝ)⁻¹
        simp only [Nat.cast_mul]
        field_simp [hn_ne]
        norm_num
      rw [hcoeff] at h0
      have h1 := congrArg ((n : ℝ) • ·) h0
      rw [smul_smul, mul_inv_cancel₀ hn_ne, one_smul] at h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
        Matrix.smul_apply, Matrix.one_apply]
      rw [h1]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, and_self, Algebra.algebraMap_eq_smul_one, smul_smul,
          Nat.cast_mul, mul_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · simp_rw [hsum_C]
      by_cases hkl : k = l
      · subst hkl
        by_cases hY : Y.1 = 0
        · have hji := h j i
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
            Matrix.smul_apply, Matrix.one_apply] at hji
          simp only [hY, ↓reduceIte, ← Finset.smul_sum, smul_smul]
          rw [hji]
          have hcoeff : (((n * FrobeniusSchurType.complex.dim : ℕ) : ℝ)⁻¹ * 2) = (n : ℝ)⁻¹ := by
            change (((n * 2 : ℕ) : ℝ)⁻¹ * 2) = (n : ℝ)⁻¹
            simp only [Nat.cast_mul]
            field_simp [hn_ne]
            norm_num
          rw [hcoeff]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, and_self, Algebra.algebraMap_eq_smul_one, smul_smul,
              Nat.cast_mul, mul_inv]
          · have hji_ne : j ≠ i := Ne.symm hij
            simp [hij, hji_ne]
        · simp [hY]
      · simp [hkl]
  | quat =>
    have hsum_H : ∀ (s : Fin n) (i j : Fin m) (Y : Fin FrobeniusSchurType.quat.dim),
        (∑ X : Fin FrobeniusSchurType.quat.dim,
          (FrobeniusSchurType.quat.stdBasis X * DMatrix.entry M s i) *
            star (FrobeniusSchurType.quat.partialConj Y
              (FrobeniusSchurType.quat.stdBasis X * DMatrix.entry M s j))) =
          (4 * realCoord .quat Y (star (DMatrix.entry M s j) * DMatrix.entry M s i)) •
            FrobeniusSchurType.quat.stdBasis Y :=
      fun s i j Y ↦ quat_sum_partialConj_entries (DMatrix.entry M s i) (DMatrix.entry M s j) Y
    conv_rhs => rw [← Matrix.ext_iff]
    refine ⟨fun h i j ↦ ?_, fun h k l i j Y ↦ ?_⟩
    · have hsum_Y :
          (((n * FrobeniusSchurType.quat.dim : ℕ) : ℝ)⁻¹) •
            (∑ s : Fin n, ∑ Y : Fin FrobeniusSchurType.quat.dim,
              (4 * realCoord .quat Y (star (DMatrix.entry M s i) * DMatrix.entry M s j)) •
                FrobeniusSchurType.quat.stdBasis Y) =
          ∑ Y : Fin FrobeniusSchurType.quat.dim,
            if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ ∧ j = i ∧ Y.1 = 0 then
              algebraMap ℝ (Quaternion ℝ) (((n * m : ℕ) : ℝ)⁻¹)
            else 0 := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        have hY_eq := h ⟨0, hn⟩ ⟨0, hn⟩ j i Y
        simp only [↓reduceIte] at hY_eq ⊢
        have hsum_s :
            (∑ s : Fin n,
              (4 * realCoord .quat Y (star (DMatrix.entry M s i) * DMatrix.entry M s j)) •
                FrobeniusSchurType.quat.stdBasis Y) =
              ∑ s : Fin n, ∑ X : Fin FrobeniusSchurType.quat.dim,
                (FrobeniusSchurType.quat.stdBasis X * DMatrix.entry M s j) *
                  star (FrobeniusSchurType.quat.partialConj Y
                    (FrobeniusSchurType.quat.stdBasis X * DMatrix.entry M s i)) :=
          Finset.sum_congr rfl fun s _ ↦ (hsum_H s j i Y).symm
        rw [hsum_s]
        exact hY_eq
      have hreconstruct :
          (∑ s : Fin n, ∑ Y : Fin FrobeniusSchurType.quat.dim,
            (4 * realCoord .quat Y (star (DMatrix.entry M s i) * DMatrix.entry M s j)) •
              FrobeniusSchurType.quat.stdBasis Y) =
          (4 : ℝ) • ∑ s : Fin n, star (DMatrix.entry M s i) * DMatrix.entry M s j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hterm : ∀ Y : Fin FrobeniusSchurType.quat.dim,
            (4 * realCoord .quat Y (star (DMatrix.entry M s i) * DMatrix.entry M s j)) •
              FrobeniusSchurType.quat.stdBasis Y =
            (4 : ℝ) • (realCoord .quat Y (star (DMatrix.entry M s i) * DMatrix.entry M s j) •
              FrobeniusSchurType.quat.stdBasis Y) := fun Y ↦ by rw [smul_smul]
        simp_rw [hterm, ← Finset.smul_sum,
          ← eq_sum_realCoord_smul_stdBasis .quat (star (DMatrix.entry M s i) * DMatrix.entry M s j)]
      rw [hreconstruct, smul_smul] at hsum_Y
      have hcoeff : (((n * FrobeniusSchurType.quat.dim : ℕ) : ℝ)⁻¹ * 4) = (n : ℝ)⁻¹ := by
        change (((n * 4 : ℕ) : ℝ)⁻¹ * 4) = (n : ℝ)⁻¹
        simp only [Nat.cast_mul]
        field_simp [hn_ne]
        norm_num
      rw [hcoeff] at hsum_Y
      have hrhs : (∑ Y : Fin FrobeniusSchurType.quat.dim,
          if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ ∧ j = i ∧ Y.1 = 0 then
            algebraMap ℝ (Quaternion ℝ) (((n * m : ℕ) : ℝ)⁻¹)
          else 0) =
          if i = j then algebraMap ℝ (Quaternion ℝ) (((n * m : ℕ) : ℝ)⁻¹) else 0 := by
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        · intro Y _ hY0
          have hY1 : Y.1 ≠ 0 := fun h ↦ hY0 (Fin.ext h)
          simp [hY1]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hrhs] at hsum_Y
      have h1 := congrArg ((n : ℝ) • ·) hsum_Y
      rw [smul_smul, mul_inv_cancel₀ hn_ne, one_smul] at h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
        Matrix.smul_apply, Matrix.one_apply]
      rw [h1]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Nat.cast_mul, mul_inv]
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hn_ne, map_one, one_mul]
      · simp [hij]
    · simp_rw [hsum_H]
      by_cases hkl : k = l
      · subst hkl
        have hji := h j i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
          Matrix.smul_apply, Matrix.one_apply] at hji
        have hinner : (∑ s : Fin n,
            (4 * realCoord .quat Y (star (DMatrix.entry M s j) * DMatrix.entry M s i)) •
              FrobeniusSchurType.quat.stdBasis Y) =
            (4 * realCoord .quat Y
              (if j = i then ((m : ℝ)⁻¹) • (1 : Quaternion ℝ) else 0)) •
              FrobeniusSchurType.quat.stdBasis Y := by
          rw [← Finset.sum_smul]
          congr 1
          rw [← Finset.mul_sum]
          congr 1
          have hlin : (∑ s : Fin n,
              realCoord .quat Y (star (DMatrix.entry M s j) * DMatrix.entry M s i)) =
              realCoord .quat Y
                (∑ s : Fin n, star (DMatrix.entry M s j) * DMatrix.entry M s i) := by
            simp only [realCoord_def, Finset.mul_sum, map_sum]
          rw [hlin, hji]
          by_cases hji_eq : j = i
          · subst hji_eq; simp
          · simp [hji_eq]
        simp only [↓reduceIte]
        rw [hinner, smul_smul]
        by_cases hij : i = j
        · subst hij
          by_cases hY : Y.1 = 0
          · have hY0 : Y = ⟨0, FrobeniusSchurType.quat.dim_pos⟩ := Fin.ext hY
            subst hY0
            rw [ite_eq_left (by simp), realCoord_def, FrobeniusSchurType.stdBasis_zero,
              star_one, one_mul, map_smul, FrobeniusSchurType.rePart_one, smul_eq_mul,
              Algebra.algebraMap_eq_smul_one]
            have hd4 : (FrobeniusSchurType.quat.dim : ℝ) = 4 := rfl
            rw [Nat.cast_mul, hd4, Nat.cast_mul]
            field_simp [hn_ne, hm_ne]
            norm_num
          · have hne0 : Y ≠ ⟨0, FrobeniusSchurType.quat.dim_pos⟩ :=
              fun h ↦ hY (congrArg Fin.val h)
            have h0 : FrobeniusSchurType.quat.rePart
                (star (FrobeniusSchurType.quat.stdBasis Y)) = 0 := by
              have horth0 := FrobeniusSchurType.quat.stdBasis.orthonormal.2 hne0
              dsimp only at horth0
              rw [FrobeniusSchurType.inner_carrier_eq_rePart, FrobeniusSchurType.stdBasis_zero,
                mul_one] at horth0
              exact horth0
            simp only [hY, ↓reduceIte, and_false, realCoord_def]
            rw [mul_smul_comm, mul_one, map_smul, h0, smul_eq_mul, mul_zero, mul_zero,
              mul_zero, zero_smul]
        · have hji_ne : j ≠ i := Ne.symm hij
          rw [ite_eq_right (fun h ↦ absurd h hji_ne)]
          simp [realCoord_def, hij]
      · simp [hkl]

/-- Square specialization ($m = n$) of the isotypic 2-design characterization: an orbit
$GM \subset \mathrm{Mat}_{n \times n}(D)$
with $\|M\|_F = 1$ is a spherical 2-design if and only if $M = \frac{1}{\sqrt{n}} U$ for some
$D$-unitary matrix $U \in \mathrm{O}_D(n)$. -/
theorem isotypic_isOrbitTwoDesign_square_iff (t : FrobeniusSchurType) {G : Type*} [Group G]
    [Fintype G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hend : ∀ f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier),
      (∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) →
      ∃ lam : t.Carrier, f = rightMulLinearLp t n lam)
    (hnotriv : ∀ v : WithLp 2 (Fin n → t.Carrier), (∀ g : G, leftMulRep t ρ g v = v) → v = 0)
    (M : DMatrix t n n) (hM_norm : ‖M‖ = 1) :
    IsOrbitTwoDesign (leftMatrixMulRep t n n ρ) M ↔
      ∃ U : Matrix (Fin n) (Fin n) t.Carrier,
        IsDUnitary t U ∧ M = (Real.sqrt (n : ℝ))⁻¹ • DMatrix.ofMatrix U := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [isotypic_isOrbitTwoDesign_iff t hn hn ρ horth hend hnotriv M hM_norm]
  constructor
  · intro hM
    refine ⟨Real.sqrt (n : ℝ) • DMatrix.toMatrix M, ?_, ?_⟩
    · rw [isDUnitary_def, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hM, smul_smul, ← sq, Real.sq_sqrt (Nat.cast_nonneg n),
        mul_inv_cancel₀ hn_ne, one_smul]
    · ext k i
      simp only [DMatrix.ofMatrix_apply, Matrix.smul_apply, DMatrix.toMatrix_apply,
        DMatrix.entry_smul, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
  · rintro ⟨U, hU, rfl⟩
    ext i j
    have hUij := congrFun (congrFun hU i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUij
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, DMatrix.toMatrix_apply,
      DMatrix.entry_smul, DMatrix.ofMatrix_apply, star_smul, star_trivial, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← Finset.smul_sum, hUij, Matrix.smul_apply, Matrix.one_apply]
    have hsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hsq]

/-- Unitary projection realization for isotypic spherical 2-designs: every spherical 2-design
orbit $GM \subset \mathrm{Mat}_{n \times m}(D)$ ($m \le n$) arises as the $\pi_{n, m}^D$-image of
the scaled unitary orbit $\{\frac{1}{\sqrt{m}} \rho(g) U \mid g \in G\}$ for some
$U \in \mathrm{O}_D(n)$. -/
theorem isotypic_twoDesign_eq_proj_unitary (t : FrobeniusSchurType) {G : Type*} [Group G]
    [Fintype G] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ρ : G →* Matrix (Fin n) (Fin n) t.Carrier)
    (horth : IsOrthogonalRep (leftMulRep t ρ))
    (hend : ∀ f : WithLp 2 (Fin n → t.Carrier) →ₗ[ℝ] WithLp 2 (Fin n → t.Carrier),
      (∀ g : G, f ∘ₗ leftMulRep t ρ g = leftMulRep t ρ g ∘ₗ f) →
      ∃ lam : t.Carrier, f = rightMulLinearLp t n lam)
    (hnotriv : ∀ v : WithLp 2 (Fin n → t.Carrier), (∀ g : G, leftMulRep t ρ g v = v) → v = 0)
    (M : DMatrix t n m) (hM_norm : ‖M‖ = 1)
    (hdes : IsOrbitTwoDesign (leftMatrixMulRep t n m ρ) M) :
    ∃ U : Matrix (Fin n) (Fin n) t.Carrier,
      IsDUnitary t U ∧
      ∀ g : G,
        leftMatrixMulRep t n m ρ g M =
          projFirstCols t hmn
            ((Real.sqrt (m : ℝ))⁻¹ • leftMatrixMulRep t n n ρ g (DMatrix.ofMatrix U)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  have hM := (isotypic_isOrbitTwoDesign_iff t hn hm ρ horth hend hnotriv M hM_norm).mp hdes
  let W : Matrix (Fin n) (Fin m) t.Carrier := Real.sqrt (m : ℝ) • DMatrix.toMatrix M
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hM, smul_smul, ← sq, Real.sq_sqrt (Nat.cast_nonneg m), mul_inv_cancel₀ hm_ne, one_smul]
  obtain ⟨U, hU, hU_proj⟩ := exists_isDUnitary_of_conjTranspose_mul_eq_one t hmn W hW
  refine ⟨U, hU, fun g ↦ ?_⟩
  have hM_eq : M = projFirstCols t hmn ((Real.sqrt (m : ℝ))⁻¹ • DMatrix.ofMatrix U) := by
    ext k i
    have hki := congrArg (fun X ↦ DMatrix.entry X k i) hU_proj
    simp only [projFirstCols_apply, DMatrix.entry_smul, DMatrix.ofMatrix_apply, W,
      Matrix.smul_apply, DMatrix.toMatrix_apply] at hki ⊢
    rw [hki, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
  rw [hM_eq, ← projFirstCols_leftMatrixMulRep, map_smul]

/-! ### 4. Theorem 1.1: Complete Classification of Spherical 2-Design Orbits -/

/-- Orthogonal isotypic component model for a representation `ρV` on `V`, identifying each
isotypic component `V i` equivariantly and isometrically with `DMatrix (t i) (n i) (m i)`
($1 \le m_i \le n_i$). -/
structure IsotypicComponentModel {G V ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρV : Representation ℝ G V) where
  /-- Orthogonal `G`-invariant isotypic subspaces `V_i ⊂ V`. -/
  subspace : ι → Submodule ℝ V
  /-- `G`-invariance of each `V_i`. -/
  invariant : ∀ i : ι, IsInvariantSubspace ρV (subspace i)
  /-- Pairwise orthogonality of distinct isotypic components. -/
  orthogonal : ∀ i j : ι, i ≠ j → ∀ x ∈ subspace i, ∀ y ∈ subspace j, ⟪x, y⟫_ℝ = 0
  /-- Direct-sum decomposition `V = ⨁_i V_i`. -/
  iSup_eq_top : iSup subspace = ⊤
  /-- Distinct isotypic components share no irreducible subrepresentations. -/
  disjoint : ∀ i j : ι, i ≠ j →
    DisjointSubreps ρV (subspace i) (subspace j) (invariant i) (invariant j)
  /-- Frobenius–Schur division-algebra type $D_i \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$. -/
  fsType : ι → FrobeniusSchurType
  /-- Dimension $n_i > 0$ of the underlying irreducible $D_i$-representation. -/
  irredDim : ι → ℕ
  /-- Multiplicity $m_i > 0$ ($m_i \le n_i$) of the irreducible representation in $V_i$. -/
  mult : ι → ℕ
  /-- Positivity of $n_i$. -/
  irredDim_pos : ∀ i : ι, 0 < irredDim i
  /-- Positivity of $m_i$. -/
  mult_pos : ∀ i : ι, 0 < mult i
  /-- Regular-representation embedding bound $m_i \le n_i$. -/
  mult_le_irredDim : ∀ i : ι, mult i ≤ irredDim i
  /-- Underlying $D_i$-unitary irreducible matrix representation
  $\rho_i : G \to \mathrm{O}_{D_i}(n_i)$. -/
  rep : ∀ i : ι, G →* Matrix (Fin (irredDim i)) (Fin (irredDim i)) (fsType i).Carrier
  /-- $D_i$-unitarity of each $\rho_i(g)$. -/
  rep_isDUnitary : ∀ (i : ι) (g : G), IsDUnitary (fsType i) (rep i g)
  /-- Schur endomorphism property $\mathrm{End}_G(D_i^{n_i}) \cong D_i^{\mathrm{op}}$. -/
  rep_end : ∀ (i : ι)
    (f : WithLp 2 (Fin (irredDim i) → (fsType i).Carrier) →ₗ[ℝ]
      WithLp 2 (Fin (irredDim i) → (fsType i).Carrier)),
    (∀ g : G, f ∘ₗ leftMulRep (fsType i) (rep i) g = leftMulRep (fsType i) (rep i) g ∘ₗ f) →
    ∃ lam : (fsType i).Carrier, f = rightMulLinearLp (fsType i) (irredDim i) lam
  /-- Non-triviality (no nonzero fixed vectors) of each $\rho_i$. -/
  rep_no_trivial : ∀ (i : ι) (v : WithLp 2 (Fin (irredDim i) → (fsType i).Carrier)),
    (∀ g : G, leftMulRep (fsType i) (rep i) g v = v) → v = 0
  /-- Linear isometric identification
  $\Phi_i : V_i \simeq_{\mathbb{R}} \mathrm{Mat}_{n_i \times m_i}(D_i)$. -/
  iso : ∀ i : ι, subspace i ≃ₗᵢ[ℝ] DMatrix (fsType i) (irredDim i) (mult i)
  /-- $G$-equivariance of $\Phi_i$ with respect to left matrix multiplication by $\rho_i(g)$. -/
  iso_equivariant : ∀ (i : ι) (g : G) (x : subspace i),
    iso i (subrep ρV (subspace i) (invariant i) g x) =
      leftMatrixMulRep (fsType i) (irredDim i) (mult i) (rep i) g (iso i x)

/-- **Classification of Spherical 2-Design Orbits**: for a representation
$V \subset \mathbb{R}[G]_0$ decomposed into isotypic components $V = \bigoplus_i V_i$ with
$V_i \cong \mathrm{Mat}_{n_i \times m_i}(D_i)$, a unit vector $v \in S(V)$ generates a spherical
2-design orbit $Gv \subset S(V)$ if and only if there exist matrices
$M_i \in \mathrm{Mat}_{n_i \times m_i}(D_i)$ with
$$\overline{M}_i^\top M_i = \frac{1}{m_i} I_{m_i}, \qquad
  \pi_{V_i}(v) = \sqrt{\frac{\dim V_i}{\dim V}} \, M_i, \qquad
  v = \bigoplus_i \sqrt{\frac{\dim V_i}{\dim V}} \, M_i.$$
Equivalently, every spherical 2-design orbit in $V$ arises as the image of a group orbit
$$G \left( \bigoplus_i \sqrt{\frac{n_i d_i}{\dim V}} \cdot \pi_{n_i, m_i}^{D_i}(U_i) \right),
  \qquad U_i \in \mathrm{O}_{D_i}(n_i).$$ -/
theorem main_classification_twoDesign {G V ι : Type*} [Group G] [Fintype G] [Fintype ι]
    [Nonempty ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρV : Representation ℝ G V) (hρV : IsOrthogonalRep ρV)
    (model : IsotypicComponentModel ρV)
    (v : V) (hv : ‖v‖ = 1) :
    IsOrbitTwoDesign ρV v ↔
      ∃ M : ∀ i : ι, DMatrix (model.fsType i) (model.irredDim i) (model.mult i),
        (∀ i : ι,
          (DMatrix.toMatrix (M i))ᴴ * DMatrix.toMatrix (M i) =
            ((model.mult i : ℝ)⁻¹) •
              (1 : Matrix (Fin (model.mult i)) (Fin (model.mult i)) (model.fsType i).Carrier)) ∧
        (∀ i : ι,
          model.iso i ((model.subspace i).orthogonalProjectionOnto v) =
            Real.sqrt ((Module.finrank ℝ (model.subspace i) : ℝ) / (Module.finrank ℝ V : ℝ)) •
              M i) ∧
        v = ∑ i : ι,
          Real.sqrt ((Module.finrank ℝ (model.subspace i) : ℝ) / (Module.finrank ℝ V : ℝ)) •
            ((model.iso i).symm (M i) : V) := by
  have hnt : ∀ i : ι, Nontrivial (model.subspace i) := by
    intro i
    have hnt_D : Nontrivial (DMatrix (model.fsType i) (model.irredDim i) (model.mult i)) := by
      refine ⟨DMatrix.stdBasisVec (model.fsType i) (model.irredDim i) (model.mult i)
        ⟨0, model.irredDim_pos i⟩ ⟨0, model.mult_pos i⟩ ⟨0, (model.fsType i).dim_pos⟩, 0, ?_⟩
      intro h0
      have hval := congrArg
        (fun X ↦ DMatrix.entry X ⟨0, model.irredDim_pos i⟩ ⟨0, model.mult_pos i⟩) h0
      simp only [DMatrix.stdBasisVec, DMatrix.entry_ofFn, DMatrix.entry_zero] at hval
      cases hfs : model.fsType i <;> rw [hfs] at hval <;>
        rw [FrobeniusSchurType.stdBasis_zero] at hval <;> exact one_ne_zero hval
    exact (model.iso i).toEquiv.nontrivial
  have hdim_sum : Module.finrank ℝ V = ∑ i : ι, Module.finrank ℝ (model.subspace i) :=
    finrank_eq_sum_finrank_of_orthogonal model.subspace model.orthogonal model.iSup_eq_top
  have hdimW_pos : ∀ i : ι, 0 < Module.finrank ℝ (model.subspace i) := fun i ↦ by
    have : Nontrivial (model.subspace i) := hnt i
    exact Module.finrank_pos
  have hdimV_pos : 0 < Module.finrank ℝ V := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [hdim_sum]
    exact Finset.sum_pos (fun i _ ↦ hdimW_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  let a : ι → ℝ := fun i ↦
    Real.sqrt ((Module.finrank ℝ (model.subspace i) : ℝ) / (Module.finrank ℝ V : ℝ))
  have ha_pos : ∀ i : ι, 0 < a i := fun i ↦
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hdimW_pos i)) (Nat.cast_pos.mpr hdimV_pos))
  have hiso_des : ∀ (i : ι) (x : model.subspace i),
      IsOrbitTwoDesign (subrep ρV (model.subspace i) (model.invariant i)) x ↔
        IsOrbitTwoDesign
          (leftMatrixMulRep (model.fsType i) (model.irredDim i) (model.mult i) (model.rep i))
          (model.iso i x) := by
    intro i x
    rw [isOrbitTwoDesign_iff_inner, isOrbitTwoDesign_iff_inner]
    refine and_congr ?_ ?_
    · constructor
      · intro h1
        have hmap := congrArg (model.iso i) h1
        rw [map_sum, map_zero] at hmap
        simpa [model.iso_equivariant] using hmap
      · intro h1
        apply (model.iso i).injective
        rw [map_sum, map_zero]
        simpa [model.iso_equivariant] using h1
    · refine ⟨fun h2 u w ↦ ?_, fun h2 u w ↦ ?_⟩
      · have h2' := h2 ((model.iso i).symm u) ((model.iso i).symm w)
        have hinner_eq : ∀ (z : DMatrix (model.fsType i) (model.irredDim i) (model.mult i)) (g : G),
            ⟪z, leftMatrixMulRep (model.fsType i) (model.irredDim i) (model.mult i)
              (model.rep i) g (model.iso i x)⟫_ℝ =
            ⟪(model.iso i).symm z,
              subrep ρV (model.subspace i) (model.invariant i) g x⟫_ℝ := fun z g ↦ by
          rw [← model.iso_equivariant, ← (model.iso i).symm.inner_map_map,
            LinearIsometryEquiv.symm_apply_apply]
        simp_rw [hinner_eq u, hinner_eq w]
        rw [h2', LinearEquiv.finrank_eq (model.iso i).toLinearEquiv,
          (model.iso i).symm.inner_map_map]
      · have h2' := h2 (model.iso i u) (model.iso i w)
        have hinner_eq : ∀ (z : model.subspace i) (g : G),
            ⟪z, subrep ρV (model.subspace i) (model.invariant i) g x⟫_ℝ =
            ⟪model.iso i z, leftMatrixMulRep (model.fsType i) (model.irredDim i) (model.mult i)
              (model.rep i) g (model.iso i x)⟫_ℝ := fun z g ↦ by
          rw [← model.iso_equivariant, (model.iso i).inner_map_map]
        simp_rw [hinner_eq u, hinner_eq w]
        rw [h2', (model.iso i).inner_map_map, ← LinearEquiv.finrank_eq (model.iso i).toLinearEquiv]
  let equiv := orthogonalDecompositionTwoDesignEquiv ρV hρV model.subspace hnt
    model.invariant model.orthogonal model.iSup_eq_top model.disjoint
  constructor
  · intro hdes
    let x := equiv ⟨v, hv, hdes⟩
    refine ⟨fun i ↦ model.iso i (x i).1, ?_, ?_, ?_⟩
    · intro i
      have horth_i : IsOrthogonalRep (leftMulRep (model.fsType i) (model.rep i)) :=
        isOrthogonalRep_leftMulRep_of_isDUnitary (model.fsType i) (model.rep i)
          (model.rep_isDUnitary i)
      have hnorm_i : ‖model.iso i (x i).1‖ = 1 := by
        rw [(model.iso i).norm_map]; exact (x i).2.1
      have hdes_i : IsOrbitTwoDesign
          (leftMatrixMulRep (model.fsType i) (model.irredDim i) (model.mult i) (model.rep i))
          (model.iso i (x i).1) :=
        (hiso_des i (x i).1).mp (x i).2.2
      exact (isotypic_isOrbitTwoDesign_iff (model.fsType i) (model.irredDim_pos i)
        (model.mult_pos i) (model.rep i) horth_i (model.rep_end i) (model.rep_no_trivial i)
        (model.iso i (x i).1) hnorm_i).mp hdes_i
    · intro i
      dsimp only
      have hproj_norm : ‖((model.subspace i).orthogonalProjectionOnto v : V)‖ = a i := by
        have hsq := norm_sq_orthogonalProjection_of_isOrbitTwoDesign ρV hρV (model.subspace i)
          (model.invariant i) hv hdes
        have hnn : 0 ≤ ‖((model.subspace i).orthogonalProjectionOnto v : V)‖ := norm_nonneg _
        dsimp only [a]
        rw [← hsq, Real.sqrt_sq hnn]
      have hxi : (x i).1 = (a i)⁻¹ • (model.subspace i).orthogonalProjectionOnto v := by
        change ‖((model.subspace i).orthogonalProjectionOnto v : V)‖⁻¹ •
          (model.subspace i).orthogonalProjectionOnto v = _
        rw [hproj_norm]
      rw [hxi, map_smul, smul_smul, mul_inv_cancel₀ (ha_pos i).ne', one_smul]
    · have hsymm : ((equiv.symm x : V)) = v :=
        congrArg Subtype.val (equiv.left_inv ⟨v, hv, hdes⟩)
      rw [← hsymm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [(model.iso i).symm_apply_apply]
  · rintro ⟨M, hM_orth, hproj, hv_eq⟩
    have hM_norm : ∀ i : ι, ‖M i‖ = 1 := fun i ↦
      DMatrix.norm_eq_one_of_conjTranspose_mul_eq (model.mult_pos i) (hM_orth i)
    have hM_des : ∀ i : ι,
        IsOrbitTwoDesign
          (leftMatrixMulRep (model.fsType i) (model.irredDim i) (model.mult i) (model.rep i))
          (M i) := fun i ↦
      (isotypic_isOrbitTwoDesign_iff (model.fsType i) (model.irredDim_pos i)
        (model.mult_pos i) (model.rep i)
        (isOrthogonalRep_leftMulRep_of_isDUnitary (model.fsType i) (model.rep i)
          (model.rep_isDUnitary i))
        (model.rep_end i) (model.rep_no_trivial i) (M i) (hM_norm i)).mpr (hM_orth i)
    let x : ∀ i : ι,
        { x : model.subspace i //
          ‖x‖ = 1 ∧ IsOrbitTwoDesign (subrep ρV (model.subspace i) (model.invariant i)) x } :=
      fun i ↦
        ⟨(model.iso i).symm (M i),
          by rw [(model.iso i).symm.norm_map]; exact hM_norm i,
          (hiso_des i ((model.iso i).symm (M i))).mpr (by simpa using hM_des i)⟩
    have hcomb := (equiv.symm x).2.2
    have hval_eq : ((equiv.symm x : V)) = v := by
      rw [hv_eq]
      rfl
    rwa [hval_eq] at hcomb

/-- Unitary-orbit projection form of the spherical 2-design orbit classification: every spherical
2-design orbit generator $v \in S(V)$ arises from $D_i$-unitary matrices
$U_i \in \mathrm{O}_{D_i}(n_i)$ via
$v = \bigoplus_i \sqrt{\frac{n_i d_i}{\dim V}} \cdot \pi_{n_i, m_i}^{D_i}(U_i)$. -/
theorem main_classification_twoDesign_unitary_proj {G V ι : Type*} [Group G] [Fintype G]
    [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (ρV : Representation ℝ G V) (hρV : IsOrthogonalRep ρV)
    (model : IsotypicComponentModel ρV)
    (v : V) (hv : ‖v‖ = 1) (hdes : IsOrbitTwoDesign ρV v) :
    ∃ U : ∀ i : ι, Matrix (Fin (model.irredDim i)) (Fin (model.irredDim i))
        (model.fsType i).Carrier,
      (∀ i : ι, IsDUnitary (model.fsType i) (U i)) ∧
      v = ∑ i : ι,
        Real.sqrt (((model.irredDim i * (model.fsType i).dim : ℕ) : ℝ) /
          (Module.finrank ℝ V : ℝ)) •
          ((model.iso i).symm
            (projFirstCols (model.fsType i) (model.mult_le_irredDim i)
              (DMatrix.ofMatrix (U i))) : V) := by
  obtain ⟨M, hM_orth, _, hv_eq⟩ := (main_classification_twoDesign ρV hρV model v hv).mp hdes
  have hU_exists : ∀ i : ι,
      ∃ U : Matrix (Fin (model.irredDim i)) (Fin (model.irredDim i)) (model.fsType i).Carrier,
        IsDUnitary (model.fsType i) U ∧
        M i = projFirstCols (model.fsType i) (model.mult_le_irredDim i)
          ((Real.sqrt (model.mult i : ℝ))⁻¹ • DMatrix.ofMatrix U) := by
    intro i
    have hm_ne : (model.mult i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (model.mult_pos i).ne'
    have hsqrt_ne : Real.sqrt (model.mult i : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (model.mult_pos i))).ne'
    let W : Matrix (Fin (model.irredDim i)) (Fin (model.mult i)) (model.fsType i).Carrier :=
      Real.sqrt (model.mult i : ℝ) • DMatrix.toMatrix (M i)
    have hW : Wᴴ * W = 1 := by
      dsimp only [W]
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hM_orth i, smul_smul, ← sq, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ hm_ne,
        one_smul]
    obtain ⟨Ui, hUi, hUi_proj⟩ :=
      exists_isDUnitary_of_conjTranspose_mul_eq_one (model.fsType i) (model.mult_le_irredDim i) W hW
    refine ⟨Ui, hUi, ?_⟩
    ext k j
    have hkj := congrArg (fun X ↦ DMatrix.entry X k j) hUi_proj
    simp only [projFirstCols_apply, DMatrix.entry_smul, DMatrix.ofMatrix_apply, W,
      Matrix.smul_apply, DMatrix.toMatrix_apply] at hkj ⊢
    rw [hkj, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
  choose U hU hM_proj using hU_exists
  refine ⟨U, hU, ?_⟩
  rw [hv_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm_pos : (0 : ℝ) < model.mult i := Nat.cast_pos.mpr (model.mult_pos i)
  rw [hM_proj i, map_smul, map_smul, Submodule.coe_smul, smul_smul]
  congr 1
  rw [LinearEquiv.finrank_eq (model.iso i).toLinearEquiv, DMatrix.finrank_eq,
    Nat.cast_mul, Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), div_mul_eq_mul_div,
    mul_right_comm (Real.sqrt (model.irredDim i : ℝ)),
    mul_assoc (Real.sqrt (model.irredDim i : ℝ) * Real.sqrt ((model.fsType i).dim : ℝ)),
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne', mul_one,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity), Nat.cast_mul]

end Papers.arxiv_2508_12580
end
