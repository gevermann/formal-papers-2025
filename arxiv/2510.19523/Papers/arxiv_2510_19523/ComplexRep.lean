module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.QuatInner
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Complex Representation $(E)_{\mathbb{C}}$, $T_{\mathbb{C}}$, and Block Matrix Calculus

This module formalizes Sections 2.3--2.4 (complex Hilbert-space representation and left-$\mathbf{j}$
block matrix calculus) of `arXiv:2510.19523` under standard Lean axioms:

1. **Complexification `ComplexRep E`**: the complex Hilbert space $(E)_{\mathbb{C}}$ with
   $\mathbb{C}$-module action $z \cdot x = x \cdot \iota_{\mathbb{C}}(z)$ and complex inner product
   $\langle x, y \rangle_{\mathbb{C}} = \mathrm{cFst}(\langle y, x \rangle_{\mathbb{H}})$, equipped
   with the antiunitary quaternionic structure `quatJ` satisfying $J^2 = -I$ and
   $\mathrm{cSnd}(\langle y, x \rangle_{\mathbb{H}}) = \langle J x, y \rangle_{\mathbb{C}}$.
2. **Complex operator representation `toComplexCLM`**: the isometric real-algebra embedding
   $(E \to_L[\mathbb{H}^{\mathrm{op}}] E) \to (E_{\mathbb{C}} \to_L[\mathbb{C}] E_{\mathbb{C}})$
   characterized by commutation with `quatJ`, respecting adjoints and invertibility, factoring
   $(Q_z(T))_{\mathbb{C}} = (T_{\mathbb{C}} - z I)(T_{\mathbb{C}} - \bar{z} I)$, and yielding
   the spectral bridge
   $s \in \sigma_S(T) \iff \mathrm{stdUpperHalfRep}(s) \in \sigma(T_{\mathbb{C}})$.
3. **Left-$\mathbf{j}$ matrix representation and $\ell^2$ splitting**: the block embedding
   $A_{\mathbb{C}} = \begin{pmatrix} A_1 & -\overline{A_2} \\ A_2 & \overline{A_1} \end{pmatrix}$
   and the unitary equivalence `(QuatL2)_ℂ ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) ×ₗ₂ ℓ²(ℕ, ℂ)`.

## Main declarations

- `Papers.arxiv_2510_19523.ComplexRep`, `Papers.arxiv_2510_19523.quatJ`.
- `Papers.arxiv_2510_19523.toComplexCLM`,
  `Papers.arxiv_2510_19523.existsUnique_toComplexCLM_of_comm_quatJ`,
  `Papers.arxiv_2510_19523.mem_sSpectrum_iff_stdUpperHalfRep_mem_spectrum`.
- `Papers.arxiv_2510_19523.paperComplexMatrix`, `Papers.arxiv_2510_19523.paperQuatMatrix`,
  `Papers.arxiv_2510_19523.quatL2ComplexEquiv`.

## Source correspondence

Corresponds to `sn-article.tex` (Section 2, lines 343--422):
- Complex vector representation $(E)_{\mathbb{C}}$ and antiunitary $J$: `ComplexRep`, `quatJ`
- Complex operator representation $T_{\mathbb{C}}$ and $S$-spectrum bridge: `toComplexCLM`,
  `toComplexCLM_sQuadraticPencil`, `mem_sSpectrum_iff_stdUpperHalfRep_mem_spectrum`
- Block matrix representation and $\ell^2(\mathbb{N}, \mathbb{H})_{\mathbb{C}}$ unitary
  equivalence: `quatLeftJst`, `quatLeftJSnd`, `paperComplexMatrix`, `paperQuatMatrix`,
  `quatL2ComplexEquiv`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal Matrix

namespace Papers.arxiv_2510_19523

section ComplexRepStruct

/-- Complexification wrapper $(E)_{\mathbb{C}}$ around a normed right quaternionic inner product
space $E$, avoiding typeclass diamonds between the real inner product on $E$ and the complex
inner product $z \mapsto \mathrm{cFst}(\langle y, x \rangle_{\mathbb{H}})$ on `ComplexRep E`. -/
@[ext]
structure ComplexRep (E : Type*) where
  /-- Construct an element of `(E)_ℂ` from a vector of `E`. -/
  ofQuat ::
  /-- Underlying vector in `E`. -/
  toQuat : E

namespace ComplexRep

variable {E : Type*}

section AlgebraicAndInner

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

section BasicOps

instance : Zero (ComplexRep E) := ⟨ofQuat 0⟩
instance : Add (ComplexRep E) := ⟨fun x y ↦ ofQuat (x.toQuat + y.toQuat)⟩
instance : Neg (ComplexRep E) := ⟨fun x ↦ ofQuat (-x.toQuat)⟩
instance : Sub (ComplexRep E) := ⟨fun x y ↦ ofQuat (x.toQuat - y.toQuat)⟩
instance : SMul ℕ (ComplexRep E) := ⟨fun n x ↦ ofQuat (n • x.toQuat)⟩
instance : SMul ℤ (ComplexRep E) := ⟨fun n x ↦ ofQuat (n • x.toQuat)⟩

instance : AddCommGroup (ComplexRep E) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toQuat
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toQuat
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem toQuat_zero : (0 : ComplexRep E).toQuat = 0 := rfl
omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem toQuat_add (x y : ComplexRep E) :
    (x + y).toQuat = x.toQuat + y.toQuat := rfl
omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem toQuat_neg (x : ComplexRep E) : (-x).toQuat = -x.toQuat := rfl
omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem toQuat_sub (x y : ComplexRep E) :
    (x - y).toQuat = x.toQuat - y.toQuat := rfl

omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem ofQuat_zero : ofQuat (0 : E) = 0 := rfl
omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem ofQuat_add (x y : E) : ofQuat (x + y) = ofQuat x + ofQuat y := rfl
omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem ofQuat_neg (x : E) : ofQuat (-x) = -ofQuat x := rfl
omit [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =] theorem ofQuat_sub (x y : E) : ofQuat (x - y) = ofQuat x - ofQuat y := rfl

instance : SMul ℂ (ComplexRep E) :=
  ⟨fun z x ↦ ofQuat (x.toQuat <• (z : ℍ))⟩

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =]
theorem ofQuat_op_smul_coeComplex (x : E) (z : ℂ) :
    ofQuat (x <• (z : ℍ)) = z • ofQuat x :=
  rfl

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
@[simp, grind =]
theorem toQuat_smul_complex (z : ℂ) (x : ComplexRep E) :
    (z • x).toQuat = x.toQuat <• (z : ℍ) :=
  rfl

instance : Module ℂ (ComplexRep E) where
  one_smul x := by ext; simp
  mul_smul z w x := by
    ext
    change x.toQuat <• ((z * w : ℂ) : ℍ) = (x.toQuat <• (w : ℍ)) <• (z : ℍ)
    have hzw : ((z * w : ℂ) : ℍ) = (w : ℍ) * (z : ℍ) := by
      calc ((z * w : ℂ) : ℍ) = ((w * z : ℂ) : ℍ) := by rw [mul_comm]
      _ = (w : ℍ) * (z : ℍ) := Quaternion.coeComplex_mul w z
    rw [hzw, op_mul, mul_smul]
  smul_zero z := by ext; simp
  smul_add z x y := by ext; simp
  add_smul z w x := by
    ext
    change x.toQuat <• ((z + w : ℂ) : ℍ) = x.toQuat <• (z : ℍ) + x.toQuat <• (w : ℍ)
    rw [Quaternion.coeComplex_add, op_add, add_smul]
  zero_smul x := by ext; simp

instance : SMul ℝ (ComplexRep E) :=
  ⟨fun r x ↦ ofQuat ((r : ℂ) • x).toQuat⟩

instance : IsScalarTower ℝ ℂ (ComplexRep E) where
  smul_assoc r z x := by
    ext
    change x.toQuat <• ((r • z : ℂ) : ℍ) = (x.toQuat <• (z : ℍ)) <• ((r : ℂ) : ℍ)
    rw [Complex.real_smul, Quaternion.coeComplex_mul,
      show ((r : ℂ) : ℍ) = (r : ℍ) from rfl, Quaternion.coe_commutes r (z : ℍ),
      op_mul, mul_smul]

noncomputable instance : Inner ℂ (ComplexRep E) :=
  ⟨fun x y ↦ Quaternion.cFst (quatInner y.toQuat x.toQuat)⟩

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
theorem inner_def (x y : ComplexRep E) :
    ⟪x, y⟫_ℂ = Quaternion.cFst (quatInner y.toQuat x.toQuat) :=
  rfl

noncomputable instance complexRepInnerCore :
    InnerProductSpace.Core ℂ (ComplexRep E) where
  inner x y := Quaternion.cFst (quatInner y.toQuat x.toQuat)
  conj_inner_symm x y := by
    change star (Quaternion.cFst (quatInner x.toQuat y.toQuat)) =
      Quaternion.cFst (quatInner y.toQuat x.toQuat)
    rw [← Quaternion.cFst_star, quatInner_conj_symm y.toQuat x.toQuat]
  re_inner_nonneg x := by
    change 0 ≤ (Quaternion.cFst (quatInner x.toQuat x.toQuat)).re
    rw [Quaternion.cFst_re, re_quatInner_self]
    positivity
  definite x hx := by
    have hre : (Quaternion.cFst (quatInner x.toQuat x.toQuat)).re = 0 := by rw [hx]; rfl
    rw [Quaternion.cFst_re, re_quatInner_self, sq_eq_zero_iff, norm_eq_zero] at hre
    ext; exact hre
  add_left x y z := by
    rw [toQuat_add, quatInner_add_right, Quaternion.cFst_add]
  smul_left x y z := by
    rw [toQuat_smul_complex, quatInner_op_smul_right, Quaternion.cFst_mul,
      Quaternion.cSnd_star, Quaternion.cSnd_coeComplex, neg_zero, zero_mul, sub_zero,
      Quaternion.cFst_star, Quaternion.cFst_coeComplex, Complex.star_def]

noncomputable instance instNormedAddCommGroupComplexRep :
    NormedAddCommGroup (ComplexRep E) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (ComplexRep E) _ _ _ complexRepInnerCore

noncomputable instance instInnerProductSpaceComplexRep :
    InnerProductSpace ℂ (ComplexRep E) :=
  InnerProductSpace.ofCore complexRepInnerCore.toCore

noncomputable instance instNormedSpaceComplexRep :
    NormedSpace ℂ (ComplexRep E) :=
  InnerProductSpace.toNormedSpace

noncomputable instance instNormedSpaceRealComplexRep :
    NormedSpace ℝ (ComplexRep E) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexRep E)

@[simp, grind =]
theorem norm_toQuat (x : ComplexRep E) : ‖x.toQuat‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hs : RCLike.re (⟪x, x⟫_ℂ : ℂ) = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have h1 : (Quaternion.cFst (quatInner x.toQuat x.toQuat)).re = ‖x‖ ^ 2 := hs
  rw [Quaternion.cFst_re, re_quatInner_self] at h1
  exact h1

@[simp, grind =]
theorem norm_ofQuat (x : E) : ‖ofQuat x‖ = ‖x‖ :=
  (norm_toQuat (ofQuat x)).symm

/-- `ofQuat : E → ComplexRep E` is an isometry. -/
theorem isometry_ofQuat : Isometry (ofQuat : E → ComplexRep E) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← ofQuat_sub, norm_ofQuat]

/-- `toQuat : ComplexRep E → E` is an isometry. -/
theorem isometry_toQuat : Isometry (toQuat : ComplexRep E → E) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← toQuat_sub, norm_toQuat]

instance [CompleteSpace E] : CompleteSpace (ComplexRep E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hfc := isometry_toQuat.uniformContinuous.comp_cauchySeq hf
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hfc
  refine ⟨ofQuat x, ?_⟩
  exact (isometry_ofQuat.continuous.tendsto x).comp hx

instance [TopologicalSpace.SeparableSpace E] : TopologicalSpace.SeparableSpace (ComplexRep E) :=
  let ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense E
  ⟨⟨ofQuat '' s, hsc.image ofQuat, fun x ↦ by
    have hx : x.toQuat ∈ closure s := hsd x.toQuat
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨ofQuat y, ⟨y, hy, rfl⟩, by rwa [isometry_ofQuat.dist_eq]⟩⟩⟩

instance [Nontrivial E] : Nontrivial (ComplexRep E) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne E
  ⟨⟨ofQuat x, ofQuat y, fun h ↦ hxy (congrArg toQuat h)⟩⟩

instance [Subsingleton E] : Subsingleton (ComplexRep E) :=
  ⟨fun x y ↦ by ext; exact Subsingleton.elim _ _⟩

end BasicOps

end AlgebraicAndInner

end ComplexRep

end ComplexRepStruct

section AntiunitaryAndOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Canonical antiunitary quaternionic structure $J : (E)_{\mathbb{C}} \to_{\mathbb{C}}^*
(E)_{\mathbb{C}}$ given by right multiplication by $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$. -/
noncomputable def quatJ : ComplexRep E →ₗᵢ⋆[ℂ] ComplexRep E where
  toFun x := .ofQuat (x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ))
  map_add' x y := by
    change ComplexRep.ofQuat ((x.toQuat + y.toQuat) <• (⟨0, 0, 1, 0⟩ : ℍ)) =
      ComplexRep.ofQuat (x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ)) +
        ComplexRep.ofQuat (y.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ))
    rw [smul_add]; rfl
  map_smul' z x := by
    change ComplexRep.ofQuat ((x.toQuat <• (z : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ)) =
      ComplexRep.ofQuat ((x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ)) <• ((star z : ℂ) : ℍ))
    have hjz : (z : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ) = (⟨0, 0, 1, 0⟩ : ℍ) * ((star z : ℂ) : ℍ) := by
      ext <;> simp
    have hact : (x.toQuat <• (z : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) =
        (x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ)) <• ((star z : ℂ) : ℍ) := by
      rw [show (x.toQuat <• (z : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) =
          op (⟨0, 0, 1, 0⟩ : ℍ) • (op (z : ℍ) • x.toQuat) from rfl,
        show (x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ)) <• ((star z : ℂ) : ℍ) =
          op ((star z : ℂ) : ℍ) • (op (⟨0, 0, 1, 0⟩ : ℍ) • x.toQuat) from rfl,
        ← mul_smul, ← mul_smul, ← op_mul, ← op_mul, hjz]
    exact congrArg ComplexRep.ofQuat hact
  norm_map' x := by
    change ‖ComplexRep.ofQuat (x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ))‖ = ‖x‖
    rw [ComplexRep.norm_ofQuat, norm_smul, norm_op]
    have hj : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ = 1 :=
      Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere Quaternion.imJ_mem_imaginaryUnitSphere
    rw [hj, one_mul, ComplexRep.norm_toQuat]

/-- Evaluation formula for `quatJ`. -/
theorem quatJ_apply (x : ComplexRep E) :
    quatJ x = .ofQuat (x.toQuat <• (⟨0, 0, 1, 0⟩ : ℍ)) :=
  rfl

/-- Applying `quatJ` twice negates every vector: $J^2 = -\mathrm{id}$. -/
@[simp, grind =]
theorem quatJ_quatJ (x : ComplexRep E) :
    quatJ (quatJ x) = -x := by
  ext
  change op (⟨0, 0, 1, 0⟩ : ℍ) • (op (⟨0, 0, 1, 0⟩ : ℍ) • x.toQuat) = -x.toQuat
  rw [← mul_smul, ← op_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere
    Quaternion.imJ_mem_imaginaryUnitSphere, op_neg, op_one, neg_smul, one_smul]

/-- Antiunitarity of `quatJ`: $\langle J x, J y \rangle_{\mathbb{C}} = \overline{\langle x, y
\rangle_{\mathbb{C}}}$. -/
theorem inner_quatJ_quatJ (x y : ComplexRep E) :
    ⟪quatJ x, quatJ y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  rw [ComplexRep.inner_def, quatJ_apply, quatJ_apply, quatInner_op_smul_left,
    quatInner_op_smul_right, mul_assoc]
  have hsj : star (⟨0, 0, 1, 0⟩ : ℍ) = -⟨0, 0, 1, 0⟩ := by ext <;> simp
  set q : ℍ := quatInner y.toQuat x.toQuat
  have hc : Quaternion.cFst ((-⟨0, 0, 1, 0⟩ : ℍ) * (q * ⟨0, 0, 1, 0⟩)) =
      star (Quaternion.cFst q) := by
    apply Complex.ext <;> simp
  rw [hsj]
  exact hc

/-- Complex inner product identity recovering `cSnd` of `quatInner`:
$\mathrm{cSnd}(\langle y, x \rangle_{\mathbb{H}}) = \langle y, J x \rangle_{\mathbb{C}}$. -/
theorem cSnd_quatInner_eq_inner (x y : ComplexRep E) :
    Quaternion.cSnd (quatInner y.toQuat x.toQuat) = ⟪y, quatJ x⟫_ℂ := by
  rw [ComplexRep.inner_def, quatJ_apply, quatInner_op_smul_left,
    quatInner_conj_symm x.toQuat y.toQuat]
  set q : ℍ := quatInner y.toQuat x.toQuat
  apply Complex.ext <;> simp [q]

/-- Decomposition of `quatInner y x` via `⟪ofQuat x, ofQuat y⟫_ℂ` and
`⟪ofQuat y, quatJ (ofQuat x)⟫_ℂ`. -/
theorem quatInner_eq_ofComplex_inner (x y : E) :
    quatInner y x =
      (⟪ComplexRep.ofQuat x, ComplexRep.ofQuat y⟫_ℂ : ℍ) +
        (⟪ComplexRep.ofQuat y, quatJ (ComplexRep.ofQuat x)⟫_ℂ : ℍ) * ⟨0, 0, 1, 0⟩ := by
  have h := Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (quatInner y x)
  rw [← ComplexRep.inner_def (ComplexRep.ofQuat x) (ComplexRep.ofQuat y),
    cSnd_quatInner_eq_inner (ComplexRep.ofQuat x) (ComplexRep.ofQuat y)] at h
  exact h.symm

section ToComplexCLM

/-- Complex linear representation $T_{\mathbb{C}} : (E)_{\mathbb{C}} \to_L[\mathbb{C}]
(E)_{\mathbb{C}}$ of a bounded right-linear operator $T : E \to_L[\mathbb{H}^{\mathrm{op}}] E$. -/
noncomputable def toComplexCLM (T : E →L[ℍᵐᵒᵖ] E) : ComplexRep E →L[ℂ] ComplexRep E where
  toFun v := .ofQuat (T v.toQuat)
  map_add' v w := by
    rw [ComplexRep.toQuat_add, T.map_add, ComplexRep.ofQuat_add]
  map_smul' z v := by
    rw [RingHom.id_apply, ComplexRep.toQuat_smul_complex]
    change ComplexRep.ofQuat (T (op (z : ℍ) • v.toQuat)) =
      ComplexRep.ofQuat (op (z : ℍ) • T v.toQuat)
    rw [T.map_smul]
  cont := ComplexRep.isometry_ofQuat.continuous.comp
    (T.continuous.comp ComplexRep.isometry_toQuat.continuous)

/-- Evaluation formula for `toComplexCLM T`. -/
@[simp, grind =]
theorem toComplexCLM_apply (T : E →L[ℍᵐᵒᵖ] E) (v : ComplexRep E) :
    toComplexCLM T v = .ofQuat (T v.toQuat) :=
  rfl

/-- Evaluation of `toComplexCLM T` on `.ofQuat x`. -/
@[simp, grind =]
theorem toComplexCLM_ofQuat (T : E →L[ℍᵐᵒᵖ] E) (x : E) :
    toComplexCLM T (.ofQuat x) = .ofQuat (T x) :=
  rfl

/-- `toComplexCLM` sends `0` to `0`. -/
@[simp, grind =]
theorem toComplexCLM_zero : toComplexCLM (0 : E →L[ℍᵐᵒᵖ] E) = 0 := by
  ext v : 1
  simp [toComplexCLM_apply]

/-- `toComplexCLM` sends `1` to `1`. -/
@[simp, grind =]
theorem toComplexCLM_one : toComplexCLM (1 : E →L[ℍᵐᵒᵖ] E) = 1 := by
  ext v : 1
  rfl

/-- `toComplexCLM` preserves operator addition. -/
@[simp, grind =]
theorem toComplexCLM_add (S T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (S + T) = toComplexCLM S + toComplexCLM T := by
  ext v : 1
  rfl

/-- `toComplexCLM` preserves operator subtraction. -/
@[simp, grind =]
theorem toComplexCLM_sub (S T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (S - T) = toComplexCLM S - toComplexCLM T := by
  ext v : 1
  rfl

/-- `toComplexCLM` preserves operator negation. -/
@[simp, grind =]
theorem toComplexCLM_neg (T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (-T) = -toComplexCLM T := by
  ext v : 1
  rfl

/-- `toComplexCLM` preserves operator composition/multiplication. -/
@[simp, grind =]
theorem toComplexCLM_mul (S T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (S * T) = toComplexCLM S * toComplexCLM T := by
  ext v : 1
  rfl

/-- `toComplexCLM` preserves real scalar multiplication. -/
@[simp, grind =]
theorem toComplexCLM_smul_real (r : ℝ) (T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (r • T) = (r : ℂ) • toComplexCLM T := by
  ext v : 1
  change ComplexRep.ofQuat (r • T v.toQuat) =
    ComplexRep.ofQuat ((T v.toQuat) <• ((r : ℂ) : ℍ))
  congr 1
  have h1 : (T v.toQuat) <• ((r : ℂ) : ℍ) = r • T v.toQuat := by
    rw [show ((r : ℂ) : ℍ) = r • (1 : ℍ) from by ext <;> simp]
    rw [op_smul, smul_assoc, op_one, one_smul]
  exact h1.symm

/-- `toComplexCLM` preserves operator powers. -/
@[simp, grind =]
theorem toComplexCLM_pow (T : E →L[ℍᵐᵒᵖ] E) (m : ℕ) :
    toComplexCLM (T ^ m) = (toComplexCLM T) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, toComplexCLM_mul, ih]

/-- `toComplexCLM` preserves the operator norm: $\|T_{\mathbb{C}}\| = \|T\|_{\mathrm{op}}$. -/
@[simp, grind =]
theorem norm_toComplexCLM (T : E →L[ℍᵐᵒᵖ] E) :
    ‖toComplexCLM T‖ = ContinuousLinearMap.ringOpNorm T := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (ContinuousLinearMap.ringOpNorm_nonneg T) fun v ↦ ?_
    rw [ComplexRep.norm_ofQuat, ← ComplexRep.norm_toQuat v]
    exact ContinuousLinearMap.le_ringOpNorm T v.toQuat
  · refine ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg (toComplexCLM T)) fun x ↦ ?_
    rw [← ComplexRep.norm_ofQuat (T x), ← ComplexRep.norm_ofQuat x]
    exact ContinuousLinearMap.le_opNorm (toComplexCLM T) (ComplexRep.ofQuat x)

/-- `toComplexCLM` is injective. -/
theorem toComplexCLM_injective :
    Function.Injective (toComplexCLM (E := E)) := by
  intro S T hST
  ext x
  have h0 := DFunLike.congr_fun hST (.ofQuat x)
  exact congrArg ComplexRep.toQuat h0

/-- `toComplexCLM` bundled as a unital $\mathbb{R}$-algebra embedding
`(E →L[ℍᵐᵒᵖ] E) →ₐ[ℝ] (ComplexRep E →L[ℂ] ComplexRep E)`. -/
noncomputable def toComplexCLMAlgHom :
    (E →L[ℍᵐᵒᵖ] E) →ₐ[ℝ] (ComplexRep E →L[ℂ] ComplexRep E) where
  toFun := toComplexCLM
  map_one' := toComplexCLM_one
  map_mul' := toComplexCLM_mul
  map_zero' := toComplexCLM_zero
  map_add' := toComplexCLM_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, toComplexCLM_smul_real,
      toComplexCLM_one]
    ext v : 1
    rfl

/-- Every operator in the image of `toComplexCLM` commutes with `quatJ`. -/
theorem toComplexCLM_comm_quatJ (T : E →L[ℍᵐᵒᵖ] E) (v : ComplexRep E) :
    toComplexCLM T (quatJ v) = quatJ (toComplexCLM T v) := by
  ext
  change T (op (⟨0, 0, 1, 0⟩ : ℍ) • v.toQuat) = op (⟨0, 0, 1, 0⟩ : ℍ) • T v.toQuat
  exact T.map_smul (op (⟨0, 0, 1, 0⟩ : ℍ)) v.toQuat

/-- Converse reconstruction: any bounded $\mathbb{C}$-linear operator $A$ on `ComplexRep E`
commuting with `quatJ` is `toComplexCLM T` for a unique bounded right-linear operator $T$ on $E$. -/
theorem existsUnique_toComplexCLM_of_comm_quatJ (A : ComplexRep E →L[ℂ] ComplexRep E)
    (hJ : ∀ v : ComplexRep E, A (quatJ v) = quatJ (A v)) :
    ∃! T : E →L[ℍᵐᵒᵖ] E, toComplexCLM T = A := by
  let T : E →L[ℍᵐᵒᵖ] E :=
    { toFun := fun x ↦ (A (.ofQuat x)).toQuat
      map_add' := fun x y ↦ by
        rw [ComplexRep.ofQuat_add, A.map_add, ComplexRep.toQuat_add]
      map_smul' := fun q x ↦ by
        set b : ℂ := Quaternion.cFst (unop q)
        set c : ℂ := Quaternion.cSnd (unop q)
        have hjc : (b : ℍ) + (c : ℍ) * ⟨0, 0, 1, 0⟩ = unop q :=
          Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (unop q)
        have hq2 : x <• unop q = x <• (b : ℍ) + (x <• (c : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) := by
          conv_lhs => rw [← hjc]
          rw [op_add, add_smul]
          congr 1
          exact mul_smul (op (⟨0, 0, 1, 0⟩ : ℍ)) (op (c : ℍ)) x
        have hc_eq : ComplexRep.ofQuat ((x <• (c : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ)) =
            quatJ (c • ComplexRep.ofQuat x) := rfl
        have hLHS : (A (.ofQuat (q • x))).toQuat =
            ((A (.ofQuat x)).toQuat) <• (b : ℍ) +
              ((A (.ofQuat x)).toQuat <• (c : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) := by
          change (A (.ofQuat (x <• unop q))).toQuat = _
          rw [hq2, ComplexRep.ofQuat_add, ComplexRep.ofQuat_op_smul_coeComplex, hc_eq,
            A.map_add, A.map_smul, hJ, A.map_smul]
          rfl
        have hRHS : q • (A (.ofQuat x)).toQuat =
            ((A (.ofQuat x)).toQuat) <• (b : ℍ) +
              ((A (.ofQuat x)).toQuat <• (c : ℍ)) <• (⟨0, 0, 1, 0⟩ : ℍ) := by
          change ((A (.ofQuat x)).toQuat) <• unop q = _
          conv_lhs => rw [← hjc]
          rw [op_add, add_smul]
          congr 1
          exact mul_smul (op (⟨0, 0, 1, 0⟩ : ℍ)) (op (c : ℍ)) (A (.ofQuat x)).toQuat
        exact hLHS.trans hRHS.symm
      cont := ComplexRep.isometry_toQuat.continuous.comp
        (A.continuous.comp ComplexRep.isometry_ofQuat.continuous) }
  refine ⟨T, ?_, fun T' hT' ↦ toComplexCLM_injective hT'⟩
  ext v : 1
  rfl

/-- In a complete quaternionic Hilbert space, the complex adjoint of $T_{\mathbb{C}}$ equals
$(T^*)_{\mathbb{C}}$. -/
@[simp, grind =]
theorem adjoint_toComplexCLM [CompleteSpace E] (T : E →L[ℍᵐᵒᵖ] E) :
    ContinuousLinearMap.adjoint (toComplexCLM T) = toComplexCLM (quatAdjoint T) := by
  ext v : 1
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ComplexRep.inner_def, ComplexRep.inner_def,
    toComplexCLM_apply, toComplexCLM_apply, quatInner_apply_right]

/-- Complex operator representation $T_{\mathbb{C}}$ is invertible if and only if $T$ is
invertible in `E →L[ℍᵐᵒᵖ] E`. -/
theorem isUnit_toComplexCLM_iff (T : E →L[ℍᵐᵒᵖ] E) :
    IsUnit (toComplexCLM T) ↔ IsUnit T := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨U, hU_eq⟩ := hU
    set B : ComplexRep E →L[ℂ] ComplexRep E := (U⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val
    have hTB : toComplexCLM T * B = 1 := by rw [← hU_eq]; exact U.mul_inv
    have hBT : B * toComplexCLM T = 1 := by rw [← hU_eq]; exact U.inv_mul
    have hBJ : ∀ v : ComplexRep E, B (quatJ v) = quatJ (B v) := fun v ↦ by
      have hinv : toComplexCLM T (B (quatJ v)) = toComplexCLM T (quatJ (B v)) := by
        calc toComplexCLM T (B (quatJ v))
            = (toComplexCLM T * B) (quatJ v) := rfl
          _ = quatJ v := by rw [hTB]; rfl
          _ = quatJ ((toComplexCLM T * B) v) := by rw [hTB]; rfl
          _ = quatJ (toComplexCLM T (B v)) := rfl
          _ = toComplexCLM T (quatJ (B v)) := (toComplexCLM_comm_quatJ T (B v)).symm
      calc B (quatJ v)
          = (B * toComplexCLM T) (B (quatJ v)) := by rw [hBT]; rfl
        _ = B (toComplexCLM T (B (quatJ v))) := rfl
        _ = B (toComplexCLM T (quatJ (B v))) := by rw [hinv]
        _ = (B * toComplexCLM T) (quatJ (B v)) := rfl
        _ = quatJ (B v) := by rw [hBT]; rfl
    obtain ⟨S, hS, _⟩ := existsUnique_toComplexCLM_of_comm_quatJ B hBJ
    refine ⟨⟨T, S, toComplexCLM_injective ?_, toComplexCLM_injective ?_⟩, rfl⟩
    · rw [toComplexCLM_mul, toComplexCLM_one, hS, hTB]
    · rw [toComplexCLM_mul, toComplexCLM_one, hS, hBT]
  · change IsUnit (toComplexCLMAlgHom T)
    exact hU.map toComplexCLMAlgHom

/-- Factorization of the complex representation of the quadratic $S$-pencil at $z \in \mathbb{C}$:
$(Q_z(T))_{\mathbb{C}} = (T_{\mathbb{C}} - z I)(T_{\mathbb{C}} - \bar{z} I)$. -/
theorem toComplexCLM_sQuadraticPencil (z : ℂ) (T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (Quaternion.sQuadraticPencil (z : ℍ) T) =
      (toComplexCLM T - (z • (1 : ComplexRep E →L[ℂ] ComplexRep E))) *
        (toComplexCLM T - (star z • (1 : ComplexRep E →L[ℂ] ComplexRep E))) := by
  have hre : ((z : ℍ).re : ℝ) = z.re := by simp
  have hnorm : ‖(z : ℍ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def', sq]
  have hzadd : z + star z = ((2 * z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
  have hzmul : z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq]
    ring
  rw [Quaternion.sQuadraticPencil_def, toComplexCLM_add, toComplexCLM_sub, toComplexCLM_pow,
    toComplexCLM_smul_real, toComplexCLM_smul_real, toComplexCLM_one, hre, hnorm, ← hzadd, ← hzmul]
  set A := toComplexCLM T
  set I : ComplexRep E →L[ℂ] ComplexRep E := 1
  have h1 : (A - z • I) * (A - star z • I) =
      A * A - (z • A + star z • A) + (z * star z) • I := by
    calc (A - z • I) * (A - star z • I)
        = A * A - A * (star z • I) - ((z • I) * A - (z • I) * (star z • I)) := by
            rw [sub_mul, mul_sub, mul_sub]
      _ = A * A - star z • A - (z • A - (z * star z) • I) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
              smul_smul, I, mul_comm (star z) z]
      _ = A * A - (z • A + star z • A) + (z * star z) • I := by abel
  rw [h1, pow_two, add_smul]

/-- Commuted factorization of the complex representation of the quadratic $S$-pencil at $z \in
\mathbb{C}$: $(Q_z(T))_{\mathbb{C}} = (T_{\mathbb{C}} - \bar{z} I)(T_{\mathbb{C}} - z I)$. -/
theorem toComplexCLM_sQuadraticPencil_comm (z : ℂ) (T : E →L[ℍᵐᵒᵖ] E) :
    toComplexCLM (Quaternion.sQuadraticPencil (z : ℍ) T) =
      (toComplexCLM T - (star z • (1 : ComplexRep E →L[ℂ] ComplexRep E))) *
        (toComplexCLM T - (z • (1 : ComplexRep E →L[ℂ] ComplexRep E))) := by
  have hstar : ((star z : ℂ) : ℍ) = star (z : ℍ) := by ext <;> simp
  rw [← Quaternion.sQuadraticPencil_star (z : ℍ) T, ← hstar,
    toComplexCLM_sQuadraticPencil, star_star]

/-- Conjugation by `quatJ` maps $T_{\mathbb{C}} - z I$ to $T_{\mathbb{C}} - \bar{z} I$. -/
theorem quatJ_sub_smul (T : E →L[ℍᵐᵒᵖ] E) (z : ℂ) (v : ComplexRep E) :
    quatJ ((toComplexCLM T - z • (1 : ComplexRep E →L[ℂ] ComplexRep E)) v) =
      (toComplexCLM T - star z • (1 : ComplexRep E →L[ℂ] ComplexRep E)) (quatJ v) := by
  simp only [sub_apply, smul_apply, map_sub, toComplexCLM_comm_quatJ]
  congr 1
  exact quatJ.map_smulₛₗ z v

/-- Complex conjugation preserves membership in `spectrum ℂ (toComplexCLM T)`. -/
theorem star_mem_spectrum_toComplexCLM_iff (T : E →L[ℍᵐᵒᵖ] E) (z : ℂ) :
    star z ∈ spectrum ℂ (toComplexCLM T) ↔ z ∈ spectrum ℂ (toComplexCLM T) := by
  suffices h : ∀ w : ℂ, w ∉ spectrum ℂ (toComplexCLM T) → star w ∉ spectrum ℂ (toComplexCLM T) by
    constructor
    · intro hs
      by_contra hn
      exact (h z hn) (by simpa [star_star] using hs)
    · intro hz
      by_contra hn
      exact (h (star z) hn) (by simpa [star_star] using hz)
  intro w hw
  rw [spectrum.mem_iff, not_not] at hw ⊢
  have hnegU : IsUnit (toComplexCLM T - w • (1 : ComplexRep E →L[ℂ] ComplexRep E)) := by
    rw [← neg_sub, IsUnit.neg_iff, ← Algebra.algebraMap_eq_smul_one]
    exact hw
  rw [Algebra.algebraMap_eq_smul_one, ← neg_sub, IsUnit.neg_iff]
  obtain ⟨V, hV⟩ := hnegU
  let B : ComplexRep E →L[ℂ] ComplexRep E :=
    { toFun := fun v ↦ quatJ ((V⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val (quatJ (-v)))
      map_add' := fun u v ↦ by simp only [neg_add, map_add]
      map_smul' := fun c u ↦ by
        simp only [smul_neg, map_neg, RingHom.id_apply]
        rw [quatJ.map_smulₛₗ, map_smul, quatJ.map_smulₛₗ, starRingEnd_self_apply]
      cont := quatJ.continuous.comp
        ((V⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val.continuous.comp
          (quatJ.continuous.comp continuous_neg)) }
  have hV_apply : ∀ v, (toComplexCLM T - w • (1 : ComplexRep E →L[ℂ] ComplexRep E)) v = V.val v :=
    fun v ↦ congrArg (fun A : ComplexRep E →L[ℂ] ComplexRep E ↦ A v) hV.symm
  refine ⟨⟨toComplexCLM T - star w • (1 : ComplexRep E →L[ℂ] ComplexRep E), B, ?_, ?_⟩, rfl⟩
  · ext v : 1
    change (toComplexCLM T - star w • (1 : ComplexRep E →L[ℂ] ComplexRep E))
        (quatJ ((V⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val (quatJ (-v)))) = v
    rw [← quatJ_sub_smul, hV_apply]
    have hvv : V.val ((V⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val (quatJ (-v))) =
        quatJ (-v) :=
      congrArg (fun A : ComplexRep E →L[ℂ] ComplexRep E ↦ A (quatJ (-v))) V.mul_inv
    rw [hvv, quatJ_quatJ, neg_neg]
  · ext v : 1
    change quatJ ((V⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val
        (quatJ (-((toComplexCLM T - star w • (1 : ComplexRep E →L[ℂ] ComplexRep E)) v)))) = v
    rw [map_neg, map_neg, map_neg]
    have hconj : quatJ ((toComplexCLM T - star w • (1 : ComplexRep E →L[ℂ] ComplexRep E)) v) =
        (toComplexCLM T - w • (1 : ComplexRep E →L[ℂ] ComplexRep E)) (quatJ v) := by
      simpa using quatJ_sub_smul T (star w) v
    rw [hconj, hV_apply]
    have hvv : (V⁻¹ : (ComplexRep E →L[ℂ] ComplexRep E)ˣ).val (V.val (quatJ v)) = quatJ v :=
      congrArg (fun A : ComplexRep E →L[ℂ] ComplexRep E ↦ A (quatJ v)) V.inv_mul
    rw [hvv, quatJ_quatJ, neg_neg]

/-- Spectral bridge: $s \in \sigma_S(T)$ if and only if
$\mathrm{stdUpperHalfRep}(s) \in \sigma_{\mathbb{C}}(T_{\mathbb{C}})$. -/
theorem mem_sSpectrum_iff_stdUpperHalfRep_mem_spectrum
    (T : E →L[ℍᵐᵒᵖ] E) (s : ℍ) :
    s ∈ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T ↔
      Quaternion.stdUpperHalfRep s ∈ spectrum ℂ (toComplexCLM T) := by
  set z : ℂ := Quaternion.stdUpperHalfRep s
  have hz_mem : (z : ℍ) ∈ Quaternion.sAxialSphere s := by
    rw [Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq]
    refine ⟨Quaternion.re_stdUpperHalfRep s, ?_⟩
    have him : ((z : ℍ).im) = z.im • (⟨0, 1, 0, 0⟩ : ℍ) := by ext <;> simp
    rw [him, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Quaternion.im_stdUpperHalfRep s ▸
        Real.sqrt_nonneg _),
      Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere Quaternion.imI_mem_imaginaryUnitSphere,
      mul_one, im_stdUpperHalfRep_eq_norm_im]
  have hs_iff : s ∈ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T ↔
      (z : ℍ) ∈ Quaternion.sSpectrum (E →L[ℍᵐᵒᵖ] E) T := by
    rw [Quaternion.mem_sSpectrum_iff, Quaternion.mem_sSpectrum_iff,
      Quaternion.sQuadraticPencil_eq_of_mem_sAxialSphere hz_mem T]
  rw [hs_iff, Quaternion.mem_sSpectrum_iff, ← isUnit_toComplexCLM_iff,
    toComplexCLM_sQuadraticPencil]
  have hcomm : Commute
      (toComplexCLM T - z • (1 : ComplexRep E →L[ℂ] ComplexRep E))
      (toComplexCLM T - star z • (1 : ComplexRep E →L[ℂ] ComplexRep E)) := by
    change _ * _ = _ * _
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_one, one_mul, smul_sub, smul_smul, mul_comm z (star z)]
    abel
  rw [hcomm.isUnit_mul_iff, not_and_or, ← IsUnit.neg_iff (a := toComplexCLM T - z • 1),
    ← IsUnit.neg_iff (a := toComplexCLM T - star z • 1), neg_sub, neg_sub,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    ← spectrum.mem_iff, ← spectrum.mem_iff, star_mem_spectrum_toComplexCLM_iff, or_self]

end ToComplexCLM

end AntiunitaryAndOperators

section PaperMatrixRepresentation

/-- First left-$\mathbf{j}$ complex coordinate $b \in \mathbb{C}$ of a quaternion
$q = b + \mathbf{j} c$. -/
def quatLeftJst (q : ℍ) : ℂ :=
  Quaternion.cFst q

/-- Second left-$\mathbf{j}$ complex coordinate $c = \overline{\mathrm{cSnd}(q)} \in \mathbb{C}$
of a quaternion $q = b + \mathbf{j} c$. -/
def quatLeftJSnd (q : ℍ) : ℂ :=
  star (Quaternion.cSnd q)

/-- Definitional unfolding of `quatLeftJst`. -/
theorem quatLeftJst_def (q : ℍ) : quatLeftJst q = Quaternion.cFst q := rfl

/-- Definitional unfolding of `quatLeftJSnd`. -/
theorem quatLeftJSnd_def (q : ℍ) :
    quatLeftJSnd q = star (Quaternion.cSnd q) := rfl

@[simp, grind =] theorem quatLeftJst_zero : quatLeftJst 0 = 0 := Quaternion.cFst_zero
@[simp, grind =] theorem quatLeftJSnd_zero : quatLeftJSnd 0 = 0 := by simp [quatLeftJSnd]
@[simp, grind =] theorem quatLeftJst_one : quatLeftJst 1 = 1 := Quaternion.cFst_one
@[simp, grind =] theorem quatLeftJSnd_one : quatLeftJSnd 1 = 0 := by simp [quatLeftJSnd]
@[simp, grind =] theorem quatLeftJst_add (p q : ℍ) :
    quatLeftJst (p + q) = quatLeftJst p + quatLeftJst q := Quaternion.cFst_add p q
@[simp, grind =] theorem quatLeftJSnd_add (p q : ℍ) :
    quatLeftJSnd (p + q) = quatLeftJSnd p + quatLeftJSnd q := by simp [quatLeftJSnd]
@[simp, grind =] theorem quatLeftJst_neg (q : ℍ) : quatLeftJst (-q) = -quatLeftJst q :=
  Quaternion.cFst_neg q
@[simp, grind =] theorem quatLeftJSnd_neg (q : ℍ) : quatLeftJSnd (-q) = -quatLeftJSnd q := by
  simp [quatLeftJSnd]

/-- Reconstruction $q = b + \mathbf{j} c$ from `quatLeftJst` and `quatLeftJSnd`. -/
theorem coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd (q : ℍ) :
    (quatLeftJst q : ℍ) + (⟨0, 0, 1, 0⟩ : ℍ) * (quatLeftJSnd q : ℍ) = q := by
  ext <;> simp [quatLeftJst, quatLeftJSnd]

/-- Norm-squared decomposition $\|q\|^2 = \|b\|^2 + \|c\|^2$ for $q = b + \mathbf{j} c$. -/
theorem norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd (q : ℍ) :
    ‖q‖ ^ 2 = ‖quatLeftJst q‖ ^ 2 + ‖quatLeftJSnd q‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, quatLeftJst_def,
    quatLeftJSnd_def, Complex.star_def, Complex.normSq_conj,
    ← Quaternion.normSq_eq_normSq_cFst_add_normSq_cSnd,
    Quaternion.normSq_eq_norm_mul_self, sq]

/-- Left-$\mathbf{j}$ complex block matrix representation $A_{\mathbb{C}} = \begin{pmatrix} A_1 &
-\overline{A_2} \\ A_2 & \overline{A_1} \end{pmatrix}$ of a quaternionic matrix $A = A_1 +
\mathbf{j} A_2$. -/
def paperComplexMatrix {m n : Type*} (A : Matrix m n ℍ) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (A.map quatLeftJst) (-(A.map (star ∘ quatLeftJSnd)))
    (A.map quatLeftJSnd) (A.map (star ∘ quatLeftJst))

/-- Inverse quaternionic matrix $M_{\mathbb{H}} = M_{11} + \mathbf{j} M_{21}$ of a block complex
matrix $M$. -/
def paperQuatMatrix {m n : Type*} (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) : Matrix m n ℍ :=
  Matrix.of fun i j ↦
    (M (Sum.inl i) (Sum.inl j) : ℍ) + (⟨0, 0, 1, 0⟩ : ℍ) * (M (Sum.inr i) (Sum.inl j) : ℍ)

@[simp, grind =]
theorem paperComplexMatrix_zero {m n : Type*} :
    paperComplexMatrix (0 : Matrix m n ℍ) = 0 := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp [paperComplexMatrix]

@[simp, grind =]
theorem paperComplexMatrix_one {n : Type*} [DecidableEq n] :
    paperComplexMatrix (1 : Matrix n n ℍ) = 1 := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> by_cases h : i = j <;>
    simp [paperComplexMatrix, Matrix.one_apply, h]

@[simp, grind =]
theorem paperComplexMatrix_add {m n : Type*} (A B : Matrix m n ℍ) :
    paperComplexMatrix (A + B) = paperComplexMatrix A + paperComplexMatrix B := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp [paperComplexMatrix, add_comm]

@[simp, grind =]
theorem paperComplexMatrix_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℍ) (B : Matrix n p ℍ) :
    paperComplexMatrix (A * B) = paperComplexMatrix A * paperComplexMatrix B := by
  ext r s
  have hfst (a b : ℍ) :
      quatLeftJst (a * b) =
        quatLeftJst a * quatLeftJst b - star (quatLeftJSnd a) * quatLeftJSnd b := by
    simp only [quatLeftJst_def, quatLeftJSnd_def, Quaternion.cFst_mul, star_star]
  have hsnd (a b : ℍ) :
      quatLeftJSnd (a * b) =
        quatLeftJSnd a * quatLeftJst b + star (quatLeftJst a) * quatLeftJSnd b := by
    simp only [quatLeftJst_def, quatLeftJSnd_def, Quaternion.cSnd_mul, star_add, star_mul,
      star_star]
    ring
  rcases r with i | i <;> rcases s with j | j
  · simp only [paperComplexMatrix, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    change quatLeftJst (∑ k, A i k * B k j) = _
    have hsum : quatLeftJst (∑ k, A i k * B k j) = ∑ k, quatLeftJst (A i k * B k j) :=
      map_sum (AddMonoidHom.mk' quatLeftJst quatLeftJst_add) _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfst]; simp [sub_eq_add_neg]
  · simp only [paperComplexMatrix, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    change -star (quatLeftJSnd (∑ k, A i k * B k j)) = _
    have hsum : quatLeftJSnd (∑ k, A i k * B k j) = ∑ k, quatLeftJSnd (A i k * B k j) :=
      map_sum (AddMonoidHom.mk' quatLeftJSnd quatLeftJSnd_add) _ _
    rw [hsum, star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsnd]; simp
  · simp only [paperComplexMatrix, Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    change quatLeftJSnd (∑ k, A i k * B k j) = _
    have hsum : quatLeftJSnd (∑ k, A i k * B k j) = ∑ k, quatLeftJSnd (A i k * B k j) :=
      map_sum (AddMonoidHom.mk' quatLeftJSnd quatLeftJSnd_add) _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsnd]; simp
  · simp only [paperComplexMatrix, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    change star (quatLeftJst (∑ k, A i k * B k j)) = _
    have hsum : quatLeftJst (∑ k, A i k * B k j) = ∑ k, quatLeftJst (A i k * B k j) :=
      map_sum (AddMonoidHom.mk' quatLeftJst quatLeftJst_add) _ _
    rw [hsum, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfst]; simp [sub_eq_add_neg, add_comm]

/-- Right scalar action law $(A \lambda)_{\mathbb{C}} = A_{\mathbb{C}} (\lambda I)_{\mathbb{C}}$. -/
theorem paperComplexMatrix_smul_right {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℍ) (q : ℍ) :
    paperComplexMatrix (Matrix.of fun i j ↦ A i j * q) =
      paperComplexMatrix A * paperComplexMatrix (Matrix.diagonal fun _ : n ↦ q) := by
  rw [← paperComplexMatrix_mul]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply, Matrix.mul_diagonal]

/-- Left inverse property $(A_{\mathbb{C}})_{\mathbb{H}} = A$. -/
@[simp, grind =]
theorem paperQuatMatrix_paperComplexMatrix {m n : Type*} (A : Matrix m n ℍ) :
    paperQuatMatrix (paperComplexMatrix A) = A := by
  apply Matrix.ext
  intro i j
  exact coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd (A i j)

/-- Right inverse property $(M_{\mathbb{H}})_{\mathbb{C}} = M$ for block matrices of the form
$[[M_1, -\overline{M_2}], [M_2, \overline{M_1}]]$. -/
theorem paperComplexMatrix_paperQuatMatrix {m n : Type*}
    (M₁ M₂ : Matrix m n ℂ) :
    paperComplexMatrix (paperQuatMatrix
      (Matrix.fromBlocks M₁ (-(M₂.map star)) M₂ (M₁.map star))) =
      Matrix.fromBlocks M₁ (-(M₂.map star)) M₂ (M₁.map star) := by
  ext r s
  have h1 : ∀ z w : ℂ, quatLeftJst ((z : ℍ) + ⟨0, 0, 1, 0⟩ * (w : ℍ)) = z := fun z w ↦ by
    apply Complex.ext <;> simp [quatLeftJst]
  have h2 : ∀ z w : ℂ, quatLeftJSnd ((z : ℍ) + ⟨0, 0, 1, 0⟩ * (w : ℍ)) = w := fun z w ↦ by
    apply Complex.ext <;> simp [quatLeftJSnd]
  rcases r with i | i <;> rcases s with j | j <;>
    simp [paperComplexMatrix, paperQuatMatrix, h1, h2]

/-- The first left-$\mathbf{j}$ coordinate sequence of `f : QuatL2` belongs to $\ell^2(\mathbb{N},
\mathbb{C})$. -/
theorem memℓp_quatLeftJst (f : QuatL2) : Memℓp (fun n ↦ quatLeftJst (f n)) 2 := by
  apply memℓp_gen
  have hle : ∀ n : ℕ, ‖quatLeftJst (f n)‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖f n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
    norm_num
    rw [norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle ((lp.memℓp f).summable (by norm_num))

/-- The second left-$\mathbf{j}$ coordinate sequence of `f : QuatL2` belongs to $\ell^2(\mathbb{N},
\mathbb{C})$. -/
theorem memℓp_quatLeftJSnd (f : QuatL2) : Memℓp (fun n ↦ quatLeftJSnd (f n)) 2 := by
  apply memℓp_gen
  have hle : ∀ n : ℕ, ‖quatLeftJSnd (f n)‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖f n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
    have hsq : ‖quatLeftJSnd (f n)‖ ^ 2 ≤ ‖f n‖ ^ 2 := by
      rw [norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd]
      exact le_add_of_nonneg_left (sq_nonneg _)
    simpa using hsq
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle ((lp.memℓp f).summable (by norm_num))

/-- First complex $\ell^2(\mathbb{N}, \mathbb{C})$ component `n ↦ quatLeftJst (x n)` of a vector
`x : QuatL2` under the decomposition $x = x_1 + \mathbf{j} x_2$. -/
def quatL2LeftPart (x : QuatL2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ quatLeftJst (x n), memℓp_quatLeftJst x⟩

/-- Second complex $\ell^2(\mathbb{N}, \mathbb{C})$ component `n ↦ quatLeftJSnd (x n)` of a vector
`x : QuatL2` under the decomposition $x = x_1 + \mathbf{j} x_2$. -/
def quatL2RightPart (x : QuatL2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ quatLeftJSnd (x n), memℓp_quatLeftJSnd x⟩

/-- Canonical unitary isomorphism `(QuatL2)_ℂ ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) ×ₗ₂ ℓ²(ℕ, ℂ)` sending
`ofQuat x` to `(quatLeftJst ∘ x, quatLeftJSnd ∘ x)`. -/
noncomputable def quatL2ComplexEquiv :
    ComplexRep QuatL2 ≃ₗᵢ[ℂ]
      WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun v := WithLp.toLp 2 (quatL2LeftPart v.toQuat, quatL2RightPart v.toQuat)
  map_add' u v := by
    apply (WithLp.equiv 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)).injective
    apply Prod.ext <;> apply lp.ext <;> funext n
    · exact quatLeftJst_add (u.toQuat n) (v.toQuat n)
    · exact quatLeftJSnd_add (u.toQuat n) (v.toQuat n)
  map_smul' z v := by
    have hmul1 (q : ℍ) (w : ℂ) : quatLeftJst (q * (w : ℍ)) = w * quatLeftJst q := by
      simp [quatLeftJst, mul_comm]
    have hmul2 (q : ℍ) (w : ℂ) : quatLeftJSnd (q * (w : ℍ)) = w * quatLeftJSnd q := by
      simp [quatLeftJSnd, star_mul, mul_comm]
    apply (WithLp.equiv 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)).injective
    apply Prod.ext <;> apply lp.ext <;> funext n
    · exact hmul1 (v.toQuat n) z
    · exact hmul2 (v.toQuat n) z
  invFun p := .ofQuat
    ⟨fun n ↦ ((WithLp.ofLp p).1 n : ℍ) + ⟨0, 0, 1, 0⟩ * ((WithLp.ofLp p).2 n : ℍ), by
      apply memℓp_gen
      have hsq : ∀ n : ℕ,
          ‖((WithLp.ofLp p).1 n : ℍ) + ⟨0, 0, 1, 0⟩ * ((WithLp.ofLp p).2 n : ℍ)‖ ^
            (2 : ℝ≥0∞).toReal =
            ‖(WithLp.ofLp p).1 n‖ ^ (2 : ℝ≥0∞).toReal +
              ‖(WithLp.ofLp p).2 n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
        norm_num
        set q : ℍ := ((WithLp.ofLp p).1 n : ℍ) + ⟨0, 0, 1, 0⟩ * ((WithLp.ofLp p).2 n : ℍ)
        have hq1 : quatLeftJst q = (WithLp.ofLp p).1 n := by
          apply Complex.ext <;> simp [q, quatLeftJst]
        have hq2 : quatLeftJSnd q = (WithLp.ofLp p).2 n := by
          apply Complex.ext <;> simp [q, quatLeftJSnd]
        have hmain := norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd q
        rw [hq1, hq2] at hmain
        exact hmain
      simp_rw [hsq]
      exact ((lp.memℓp (WithLp.ofLp p).1).summable (by norm_num)).add
        ((lp.memℓp (WithLp.ofLp p).2).summable (by norm_num))⟩
  left_inv v := by
    refine ComplexRep.ext (lp.ext (funext fun n ↦ ?_))
    exact coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd (v.toQuat n)
  right_inv p := by
    apply (WithLp.equiv 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)).injective
    apply Prod.ext <;> apply lp.ext <;> funext n
    · apply Complex.ext <;> simp [quatL2LeftPart, quatLeftJst]
    · apply Complex.ext <;> simp [quatL2RightPart, quatLeftJSnd]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hp : ‖WithLp.toLp 2 (quatL2LeftPart v.toQuat, quatL2RightPart v.toQuat)‖ ^ 2 =
        ‖quatL2LeftPart v.toQuat‖ ^ 2 + ‖quatL2RightPart v.toQuat‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 _
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f := v.toQuat)
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f := quatL2LeftPart v.toQuat)
    have h3 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f := quatL2RightPart v.toQuat)
    norm_num at h1 h2 h3
    have hs1 : Summable fun n : ℕ ↦ ‖quatL2LeftPart v.toQuat n‖ ^ 2 := by
      simpa using (lp.memℓp (quatL2LeftPart v.toQuat)).summable (by norm_num)
    have hs2 : Summable fun n : ℕ ↦ ‖quatL2RightPart v.toQuat n‖ ^ 2 := by
      simpa using (lp.memℓp (quatL2RightPart v.toQuat)).summable (by norm_num)
    have hsum : ‖quatL2LeftPart v.toQuat‖ ^ 2 + ‖quatL2RightPart v.toQuat‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [h1, h2, h3, ← hs1.tsum_add hs2]
      refine tsum_congr fun n ↦ (norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd (v.toQuat n)).symm
    exact hp.trans hsum

end PaperMatrixRepresentation

end Papers.arxiv_2510_19523
