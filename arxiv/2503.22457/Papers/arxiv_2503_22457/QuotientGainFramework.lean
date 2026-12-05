module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import Papers.arxiv_2503_22457.SymmetricFramework
public import Papers.arxiv_2503_22457.GainFramework

/-!
# Quotient Gain Frameworks, Complexification, and Covering Reconstruction

This module formalizes Section 3.2 of Kastis and Kitson, Remark 3.3, and the covering-framework
flex isomorphism remarked after Proposition 2.11, under standard Lean axioms.

## Main declarations

- Complexification: `ComplexifiedHilbert`, `complexifyLinearIsometryEquiv`,
  `complexifyLinearIsometryHom`, `complexifyAffineIsometryEquiv`,
  `complexifyAffineIsometryHom`, `complexifyTau`, `dτ_complexifyTau`.
- Quotient gain framework: `vertexOrbitSetoid`, `VertexOrbit`, `edgeOrbitSetoid`, `EdgeOrbit`,
  `DirectedEdgeOrbit`, `QuotientOrientation`, `existsUnique_quotientGain`,
  `QuotientOrientation.quotientGain`, `QuotientOrientation.toGainFramework`,
  `QuotientOrientation.quotientGain_ne_of_parallel`,
  `QuotientOrientation.quotientGain_ne_zero_of_loop`,
  `QuotientOrientation.quotientGain_add_ne_zero_of_opposite`.
- Covering reconstruction: `coveringGraph`, `coveringTheta`,
  `QuotientOrientation.coveringGraphEquiv`, `coveringFramework_unique`.
- Remark 3.3 and flex equivalence: `realPartVec`, `imagPartVec`,
  `GainFramework.isBoundedInfinitesimalFlex_realPartVec`,
  `GainFramework.isBoundedInfinitesimalFlex_imagPartVec`, `IsBoundedRealInfinitesimalFlex`,
  `boundedRealInfinitesimalFlexSubmodule`, `realBoundedInfinitesimalFlexSubmodule`,
  `QuotientOrientation.boundedRealFlexEquiv`.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Section 3.2(i)–(v) (lines 726–735): `ComplexifiedHilbert`, `complexifyLinearIsometryEquiv`,
  `complexifyAffineIsometryEquiv`, `complexifyTau`, `vertexOrbitSetoid`, `edgeOrbitSetoid`,
  `DirectedEdgeOrbit`, `QuotientOrientation`, `existsUnique_quotientGain`,
  `QuotientOrientation.toGainFramework`.
- Section 3.2 covering graph and uniqueness (line 736): `coveringGraph`, `coveringTheta`,
  `QuotientOrientation.coveringGraphEquiv`, `coveringFramework_unique`.
- Section 3.2(i)–(ii) gain properties (lines 737–742):
  `QuotientOrientation.quotientGain_ne_of_parallel`,
  `QuotientOrientation.quotientGain_ne_zero_of_loop`,
  `QuotientOrientation.quotientGain_add_ne_zero_of_opposite`.
- Remark 3.3 (lines 744–746): `realPartVec`, `imagPartVec`,
  `GainFramework.isBoundedInfinitesimalFlex_realPartVec`,
  `GainFramework.isBoundedInfinitesimalFlex_imagPartVec`,
  `QuotientOrientation.isBoundedInfinitesimalFlex_realPartVec`,
  `QuotientOrientation.isBoundedInfinitesimalFlex_imagPartVec`.
- Remark after Proposition 2.11 (lines 560–562): `IsBoundedRealInfinitesimalFlex`,
  `boundedRealInfinitesimalFlexSubmodule`, `realBoundedInfinitesimalFlexSubmodule`,
  `QuotientOrientation.isBoundedInfinitesimalFlex_liftRealField_iff`,
  `QuotientOrientation.boundedRealFlexEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Function Set TauCeti Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2503_22457

/-! ### Section 3.2(v): Complexification of real Hilbert spaces and isometries -/

section Complexification

/-- Hilbert-space complexification $X_{\mathbb{C}}$ of a real inner product space $X$ via
`TauCeti.Analysis.InnerProductSpace.Complexification`. -/
abbrev ComplexifiedHilbert (X : Type*) := WithLp 2 (TauCeti.Complexification X)

section LinearIsometry

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Complexification of a real linear isometric equivalence $L : X \simeq_{\mathrm{li}} Y$. -/
def complexifyLinearIsometryEquiv (L : X ≃ₗᵢ[ℝ] Y) :
    ComplexifiedHilbert X ≃ₗᵢ[ℂ] ComplexifiedHilbert Y where
  toLinearEquiv :=
    { toFun := L.toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2
      invFun := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun z ↦ by
        have h := DFunLike.congr_fun (ContinuousLinearMap.complexifyL2_comp
          L.symm.toContinuousLinearEquiv.toContinuousLinearMap
          L.toContinuousLinearEquiv.toContinuousLinearMap) z
        have hid : L.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            L.toContinuousLinearEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℝ X := by
          ext x; simp
        rw [hid, ContinuousLinearMap.complexifyL2_id] at h; simpa using h.symm
      right_inv := fun z ↦ by
        have h := DFunLike.congr_fun (ContinuousLinearMap.complexifyL2_comp
          L.toContinuousLinearEquiv.toContinuousLinearMap
          L.symm.toContinuousLinearEquiv.toContinuousLinearMap) z
        have hid : L.toContinuousLinearEquiv.toContinuousLinearMap.comp
            L.symm.toContinuousLinearEquiv.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y := by
          ext y; simp
        rw [hid, ContinuousLinearMap.complexifyL2_id] at h; simpa using h.symm }
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    change ‖(L.toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2 z).ofLp.re‖ ^ 2 +
      ‖(L.toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2 z).ofLp.im‖ ^ 2 =
      ‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2
    rw [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
    simp

theorem complexifyLinearIsometryEquiv_def (L : X ≃ₗᵢ[ℝ] Y) :
    (complexifyLinearIsometryEquiv L : ComplexifiedHilbert X → ComplexifiedHilbert Y) =
      L.toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2 := by rfl

theorem complexifyLinearIsometryEquiv_apply (L : X ≃ₗᵢ[ℝ] Y) (z : ComplexifiedHilbert X) :
    complexifyLinearIsometryEquiv L z =
      L.toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2 z := by rfl

@[simp, grind =]
theorem complexifyLinearIsometryEquiv_symm (L : X ≃ₗᵢ[ℝ] Y) :
    (complexifyLinearIsometryEquiv L).symm = complexifyLinearIsometryEquiv L.symm := by
  ext z; rfl

@[simp, grind =]
theorem complexifyLinearIsometryEquiv_re (L : X ≃ₗᵢ[ℝ] Y) (z : ComplexifiedHilbert X) :
    (complexifyLinearIsometryEquiv L z).ofLp.re = L z.ofLp.re := by
  rw [complexifyLinearIsometryEquiv_apply, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]; rfl

@[simp, grind =]
theorem complexifyLinearIsometryEquiv_im (L : X ≃ₗᵢ[ℝ] Y) (z : ComplexifiedHilbert X) :
    (complexifyLinearIsometryEquiv L z).ofLp.im = L z.ofLp.im := by
  rw [complexifyLinearIsometryEquiv_apply, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]; rfl

@[simp, grind =]
theorem complexifyLinearIsometryEquiv_toLp_ofReal (L : X ≃ₗᵢ[ℝ] Y) (x : X) :
    complexifyLinearIsometryEquiv L (WithLp.toLp 2 (Complexification.ofReal x)) =
      WithLp.toLp 2 (Complexification.ofReal (L x)) := by
  apply WithLp.ofLp_injective 2; ext <;> simp

@[simp]
theorem complexifyLinearIsometryEquiv_refl :
    complexifyLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ X) =
      LinearIsometryEquiv.refl ℂ (ComplexifiedHilbert X) := by
  ext z; apply WithLp.ofLp_injective 2; ext <;> simp

theorem complexifyLinearIsometryEquiv_trans (L₁ : X ≃ₗᵢ[ℝ] Y) (L₂ : Y ≃ₗᵢ[ℝ] Z) :
    complexifyLinearIsometryEquiv (L₁.trans L₂) =
      (complexifyLinearIsometryEquiv L₁).trans (complexifyLinearIsometryEquiv L₂) := by
  ext z; apply WithLp.ofLp_injective 2; ext <;> simp

/-- Group homomorphism $O(X) \to U(X_{\mathbb{C}})$ complexifying orthogonal operators on $X$. -/
def complexifyLinearIsometryHom :
    (X ≃ₗᵢ[ℝ] X) →* (ComplexifiedHilbert X ≃ₗᵢ[ℂ] ComplexifiedHilbert X) where
  toFun := complexifyLinearIsometryEquiv
  map_one' := by ext z; apply WithLp.ofLp_injective 2; ext <;> simp
  map_mul' _ _ := by ext z; apply WithLp.ofLp_injective 2; ext <;> simp

theorem complexifyLinearIsometryHom_def :
    (complexifyLinearIsometryHom : (X ≃ₗᵢ[ℝ] X) → _) = complexifyLinearIsometryEquiv := by rfl

@[simp, grind =]
theorem complexifyLinearIsometryHom_apply (L : X ≃ₗᵢ[ℝ] X) :
    complexifyLinearIsometryHom L = complexifyLinearIsometryEquiv L := by rfl

end LinearIsometry

section AffineIsometry

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Complexification $T_{\mathbb{C}}(z) = (dT)_{\mathbb{C}}(z) + T(0)$ of a real affine isometric
equivalence $T \in \mathrm{Isom}(X)$. -/
def complexifyAffineIsometryEquiv (T : X ≃ᵃⁱ[ℝ] X) :
    ComplexifiedHilbert X ≃ᵃⁱ[ℂ] ComplexifiedHilbert X :=
  AffineIsometryEquiv.mk'
    (fun z ↦ complexifyLinearIsometryEquiv (realLinearPartHom T) z +
      WithLp.toLp 2 (Complexification.ofReal (T 0)))
    (complexifyLinearIsometryEquiv (realLinearPartHom T))
    (0 : ComplexifiedHilbert X)
    (fun _ ↦ by simp only [vsub_eq_sub, sub_zero, vadd_eq_add, map_zero, zero_add])

theorem complexifyAffineIsometryEquiv_def (T : X ≃ᵃⁱ[ℝ] X) (z : ComplexifiedHilbert X) :
    complexifyAffineIsometryEquiv T z =
      complexifyLinearIsometryEquiv (realLinearPartHom T) z +
        WithLp.toLp 2 (Complexification.ofReal (T 0)) := by rfl

theorem complexifyAffineIsometryEquiv_apply (T : X ≃ᵃⁱ[ℝ] X) (z : ComplexifiedHilbert X) :
    complexifyAffineIsometryEquiv T z =
      complexifyLinearIsometryEquiv (realLinearPartHom T) z +
        WithLp.toLp 2 (Complexification.ofReal (T 0)) := by rfl

@[simp, grind =]
theorem complexifyAffineIsometryEquiv_linearIsometryEquiv (T : X ≃ᵃⁱ[ℝ] X) :
    (complexifyAffineIsometryEquiv T).linearIsometryEquiv =
      complexifyLinearIsometryEquiv (realLinearPartHom T) := by
  ext z
  have h := (complexifyAffineIsometryEquiv T).map_vsub z 0
  simp only [vsub_eq_sub, sub_zero, complexifyAffineIsometryEquiv_apply, map_zero, zero_add,
    add_sub_cancel_right] at h
  exact h.symm

@[simp, grind =]
theorem complexifyAffineIsometryEquiv_re (T : X ≃ᵃⁱ[ℝ] X) (z : ComplexifiedHilbert X) :
    (complexifyAffineIsometryEquiv T z).ofLp.re = T z.ofLp.re := by
  rw [complexifyAffineIsometryEquiv_apply, WithLp.ofLp_add, Complexification.add_re,
    complexifyLinearIsometryEquiv_re, WithLp.ofLp_toLp, Complexification.ofReal_re,
    ← affineIsometryEquiv_apply_eq_real]

@[simp, grind =]
theorem complexifyAffineIsometryEquiv_im (T : X ≃ᵃⁱ[ℝ] X) (z : ComplexifiedHilbert X) :
    (complexifyAffineIsometryEquiv T z).ofLp.im = realLinearPartHom T z.ofLp.im := by
  rw [complexifyAffineIsometryEquiv_apply, WithLp.ofLp_add, Complexification.add_im,
    complexifyLinearIsometryEquiv_im, WithLp.ofLp_toLp, Complexification.ofReal_im, add_zero]

@[simp, grind =]
theorem complexifyAffineIsometryEquiv_toLp_ofReal (T : X ≃ᵃⁱ[ℝ] X) (x : X) :
    complexifyAffineIsometryEquiv T (WithLp.toLp 2 (Complexification.ofReal x)) =
      WithLp.toLp 2 (Complexification.ofReal (T x)) := by
  apply WithLp.ofLp_injective 2; ext <;> simp

/-- Group homomorphism $\mathrm{Isom}(X) \to \mathrm{Isom}(X_{\mathbb{C}})$ complexifying real
affine isometric equivalences. -/
def complexifyAffineIsometryHom :
    (X ≃ᵃⁱ[ℝ] X) →* (ComplexifiedHilbert X ≃ᵃⁱ[ℂ] ComplexifiedHilbert X) where
  toFun := complexifyAffineIsometryEquiv
  map_one' := by
    have h1 : realLinearPartHom (1 : X ≃ᵃⁱ[ℝ] X) = 1 := map_one _
    ext z; apply WithLp.ofLp_injective 2; ext
    · simp
    · rw [complexifyAffineIsometryEquiv_im, h1]; rfl
  map_mul' _ _ := by
    ext z; apply WithLp.ofLp_injective 2; ext
    · simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
        complexifyAffineIsometryEquiv_re]
    · simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
        complexifyAffineIsometryEquiv_im, map_mul, LinearIsometryEquiv.coe_mul]

theorem complexifyAffineIsometryHom_def :
    (complexifyAffineIsometryHom : (X ≃ᵃⁱ[ℝ] X) → _) = complexifyAffineIsometryEquiv := by rfl

@[simp, grind =]
theorem complexifyAffineIsometryHom_apply (T : X ≃ᵃⁱ[ℝ] X) :
    complexifyAffineIsometryHom T = complexifyAffineIsometryEquiv T := by rfl

/-- Complexified affine isometric action
$\tau_{\mathbb{C}} : \Gamma \to \mathrm{Isom}(X_{\mathbb{C}})$ associated to
$\tau : \Gamma \to \mathrm{Isom}(X)$. -/
def complexifyTau {Γ : Type*} [AddCommGroup Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) :
    Multiplicative Γ →* (ComplexifiedHilbert X ≃ᵃⁱ[ℂ] ComplexifiedHilbert X) :=
  complexifyAffineIsometryHom.comp τ

theorem complexifyTau_def {Γ : Type*} [AddCommGroup Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) :
    complexifyTau τ = complexifyAffineIsometryHom.comp τ := by rfl

@[simp, grind =]
theorem complexifyTau_apply {Γ : Type*} [AddCommGroup Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X))
    (g : Multiplicative Γ) : complexifyTau τ g = complexifyAffineIsometryEquiv (τ g) := by rfl

@[simp, grind =]
theorem dτ_complexifyTau {Γ : Type*} [AddCommGroup Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X))
    (g : Multiplicative Γ) :
    dτ (complexifyTau τ) g = complexifyLinearIsometryEquiv (realDτ τ g) := by
  rw [← dτ_apply_linearIsometryEquiv, complexifyTau_apply,
    complexifyAffineIsometryEquiv_linearIsometryEquiv, realDτ_def, MonoidHom.comp_apply]

theorem dτ_complexifyTau_re {Γ : Type*} [AddCommGroup Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X))
    (g : Multiplicative Γ) (z : ComplexifiedHilbert X) :
    (dτ (complexifyTau τ) g z).ofLp.re = realDτ τ g z.ofLp.re := by
  rw [dτ_complexifyTau, complexifyLinearIsometryEquiv_re]

theorem dτ_complexifyTau_im {Γ : Type*} [AddCommGroup Γ] (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X))
    (g : Multiplicative Γ) (z : ComplexifiedHilbert X) :
    (dτ (complexifyTau τ) g z).ofLp.im = realDτ τ g z.ofLp.im := by
  rw [dτ_complexifyTau, complexifyLinearIsometryEquiv_im]

theorem dτ_complexifyTau_toLp_ofReal {Γ : Type*} [AddCommGroup Γ]
    (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (g : Multiplicative Γ) (x : X) :
    dτ (complexifyTau τ) g (WithLp.toLp 2 (Complexification.ofReal x)) =
      WithLp.toLp 2 (Complexification.ofReal (realDτ τ g x)) := by
  rw [dτ_complexifyTau, complexifyLinearIsometryEquiv_toLp_ofReal]

end AffineIsometry

end Complexification

/-! ### Section 3.2(i)–(v): Quotient gain graphs and gain frameworks -/

section QuotientConstruction

variable {Γ V X Y : Type*} [AddCommGroup Γ] {G : SimpleGraph V}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma theta_zero (𝒢 : SymmetricFramework Γ G X Y) (v : V) :
    𝒢.θ (Multiplicative.ofAdd 0) v = v := by rw [ofAdd_zero, map_one]; rfl

private lemma theta_add (𝒢 : SymmetricFramework Γ G X Y) (γ₁ γ₂ : Γ) (v : V) :
    𝒢.θ (Multiplicative.ofAdd (γ₁ + γ₂)) v =
      𝒢.θ (Multiplicative.ofAdd γ₁) (𝒢.θ (Multiplicative.ofAdd γ₂) v) := by
  rw [ofAdd_add, map_mul]; rfl

private lemma theta_neg_apply (𝒢 : SymmetricFramework Γ G X Y) (γ : Γ) (v : V) :
    𝒢.θ (Multiplicative.ofAdd (-γ)) (𝒢.θ (Multiplicative.ofAdd γ) v) = v := by
  rw [← theta_add, neg_add_cancel, theta_zero]

private lemma theta_injective_group (𝒢 : SymmetricFramework Γ G X Y) {γ₁ γ₂ : Γ} {v : V}
    (h : 𝒢.θ (Multiplicative.ofAdd γ₁) v = 𝒢.θ (Multiplicative.ofAdd γ₂) v) : γ₁ = γ₂ := by
  have hfix : 𝒢.θ (Multiplicative.ofAdd (γ₁ - γ₂)) v = v := by
    rw [sub_eq_add_neg, add_comm, theta_add, h, theta_neg_apply]
  by_contra hne
  exact 𝒢.free_vert (γ₁ - γ₂) (sub_ne_zero.mpr hne) v hfix

/-- Vertex-orbit equivalence relation on $V$: $v \sim w$ iff $v = \gamma w$ for some
$\gamma \in \Gamma$. -/
def vertexOrbitSetoid (𝒢 : SymmetricFramework Γ G X Y) : Setoid V where
  r v w := ∃ γ : Γ, 𝒢.θ (Multiplicative.ofAdd γ) w = v
  iseqv :=
    { refl := fun v ↦ ⟨0, theta_zero 𝒢 v⟩
      symm := fun ⟨γ, h⟩ ↦ ⟨-γ, by rw [← h, theta_neg_apply]⟩
      trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₁ + γ₂, by rw [theta_add, h₂, h₁]⟩ }

theorem vertexOrbitSetoid_r_iff (𝒢 : SymmetricFramework Γ G X Y) (v w : V) :
    (vertexOrbitSetoid 𝒢).r v w ↔ ∃ γ : Γ, 𝒢.θ (Multiplicative.ofAdd γ) w = v := by rfl

/-- Quotient vertex set $V_0 = V / \Gamma$ of a $\Gamma$-symmetric framework. -/
abbrev VertexOrbit (𝒢 : SymmetricFramework Γ G X Y) := Quotient (vertexOrbitSetoid 𝒢)

@[simp, grind =]
theorem vertexOrbit_mk_theta (𝒢 : SymmetricFramework Γ G X Y) (γ : Γ) (v : V) :
    Quotient.mk (vertexOrbitSetoid 𝒢) (𝒢.θ (Multiplicative.ofAdd γ) v) =
      Quotient.mk (vertexOrbitSetoid 𝒢) v :=
  Quotient.sound ⟨γ, rfl⟩

/-- Undirected edge-orbit equivalence relation on $E(G)$. -/
def edgeOrbitSetoid (𝒢 : SymmetricFramework Γ G X Y) : Setoid G.edgeSet where
  r e₁ e₂ := ∃ γ : Γ, Sym2.map (𝒢.θ (Multiplicative.ofAdd γ)) e₂.1 = e₁.1
  iseqv :=
    { refl := fun e ↦ ⟨0, by
        have hid : (𝒢.θ (Multiplicative.ofAdd 0) : V → V) = id := funext (theta_zero 𝒢)
        rw [hid, Sym2.map_id, id_eq]⟩
      symm := fun ⟨γ, h⟩ ↦ ⟨-γ, by
        rw [← h, Sym2.map_map]
        have hid : (𝒢.θ (Multiplicative.ofAdd (-γ)) ∘ 𝒢.θ (Multiplicative.ofAdd γ) : V → V) = id :=
          funext (theta_neg_apply 𝒢 γ)
        rw [hid, Sym2.map_id, id_eq]⟩
      trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₁ + γ₂, by
        have hcomp : (𝒢.θ (Multiplicative.ofAdd (γ₁ + γ₂)) : V → V) =
            𝒢.θ (Multiplicative.ofAdd γ₁) ∘ 𝒢.θ (Multiplicative.ofAdd γ₂) :=
          funext (theta_add 𝒢 γ₁ γ₂)
        rw [hcomp, ← Sym2.map_map, h₂, h₁]⟩ }

theorem edgeOrbitSetoid_r_iff (𝒢 : SymmetricFramework Γ G X Y) (e₁ e₂ : G.edgeSet) :
    (edgeOrbitSetoid 𝒢).r e₁ e₂ ↔
      ∃ γ : Γ, Sym2.map (𝒢.θ (Multiplicative.ofAdd γ)) e₂.1 = e₁.1 := by rfl

/-- Quotient undirected edge set $E_0 = E / \Gamma$ of a $\Gamma$-symmetric framework. -/
abbrev EdgeOrbit (𝒢 : SymmetricFramework Γ G X Y) := Quotient (edgeOrbitSetoid 𝒢)

/-- Directed edge of a simple graph $G$, consisting of an ordered adjacent pair $(v, w)$. -/
abbrev DirectedEdge (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}

/-- Directed edge-orbit equivalence relation on ordered adjacent pairs of $G$. -/
def directedEdgeOrbitSetoid (𝒢 : SymmetricFramework Γ G X Y) : Setoid (DirectedEdge G) where
  r d₁ d₂ := ∃ γ : Γ,
    𝒢.θ (Multiplicative.ofAdd γ) d₂.1.1 = d₁.1.1 ∧
      𝒢.θ (Multiplicative.ofAdd γ) d₂.1.2 = d₁.1.2
  iseqv :=
    { refl := fun d ↦ ⟨0, theta_zero 𝒢 d.1.1, theta_zero 𝒢 d.1.2⟩
      symm := fun ⟨γ, h₁, h₂⟩ ↦
        ⟨-γ, by rw [← h₁, theta_neg_apply], by rw [← h₂, theta_neg_apply]⟩
      trans := fun ⟨γ₁, h₁₁, h₁₂⟩ ⟨γ₂, h₂₁, h₂₂⟩ ↦
        ⟨γ₁ + γ₂, by rw [theta_add, h₂₁, h₁₁], by rw [theta_add, h₂₂, h₁₂]⟩ }

theorem directedEdgeOrbitSetoid_r_iff (𝒢 : SymmetricFramework Γ G X Y) (d₁ d₂ : DirectedEdge G) :
    (directedEdgeOrbitSetoid 𝒢).r d₁ d₂ ↔
      ∃ γ : Γ, 𝒢.θ (Multiplicative.ofAdd γ) d₂.1.1 = d₁.1.1 ∧
        𝒢.θ (Multiplicative.ofAdd γ) d₂.1.2 = d₁.1.2 := by rfl

/-- Quotient set of directed edge orbits of a $\Gamma$-symmetric framework. -/
abbrev DirectedEdgeOrbit (𝒢 : SymmetricFramework Γ G X Y) := Quotient (directedEdgeOrbitSetoid 𝒢)

namespace DirectedEdgeOrbit

variable {𝒢 : SymmetricFramework Γ G X Y}

/-- Source vertex orbit $[v]$ of a directed edge orbit $[(v, w)]$. -/
def src : DirectedEdgeOrbit 𝒢 → VertexOrbit 𝒢 :=
  Quotient.lift (fun d ↦ Quotient.mk (vertexOrbitSetoid 𝒢) d.1.1) fun _ _ ⟨γ, h₁, _⟩ ↦
    Quotient.sound ⟨γ, h₁⟩

/-- Target vertex orbit $[w]$ of a directed edge orbit $[(v, w)]$. -/
def tgt : DirectedEdgeOrbit 𝒢 → VertexOrbit 𝒢 :=
  Quotient.lift (fun d ↦ Quotient.mk (vertexOrbitSetoid 𝒢) d.1.2) fun _ _ ⟨γ, _, h₂⟩ ↦
    Quotient.sound ⟨γ, h₂⟩

@[simp, grind =]
theorem src_mk (𝒢 : SymmetricFramework Γ G X Y) (d : DirectedEdge G) :
    src (Quotient.mk (directedEdgeOrbitSetoid 𝒢) d) = Quotient.mk (vertexOrbitSetoid 𝒢) d.1.1 := by
  rfl

@[simp, grind =]
theorem tgt_mk (𝒢 : SymmetricFramework Γ G X Y) (d : DirectedEdge G) :
    tgt (Quotient.mk (directedEdgeOrbitSetoid 𝒢) d) = Quotient.mk (vertexOrbitSetoid 𝒢) d.1.2 := by
  rfl

/-- Orientation-reversal involution $[(v, w)] \mapsto [(w, v)]$ on directed edge orbits. -/
def rev : DirectedEdgeOrbit 𝒢 → DirectedEdgeOrbit 𝒢 :=
  Quotient.lift (fun d ↦ Quotient.mk (directedEdgeOrbitSetoid 𝒢) ⟨(d.1.2, d.1.1), d.2.symm⟩)
    fun _ _ ⟨γ, h₁, h₂⟩ ↦ Quotient.sound ⟨γ, h₂, h₁⟩

@[simp, grind =]
theorem rev_mk (𝒢 : SymmetricFramework Γ G X Y) (d : DirectedEdge G) :
    rev (Quotient.mk (directedEdgeOrbitSetoid 𝒢) d) =
      Quotient.mk (directedEdgeOrbitSetoid 𝒢) ⟨(d.1.2, d.1.1), d.2.symm⟩ := by rfl

@[simp, grind =]
theorem rev_rev (d : DirectedEdgeOrbit 𝒢) : d.rev.rev = d := Quotient.inductionOn d fun _ ↦ rfl

@[simp, grind =]
theorem src_rev (d : DirectedEdgeOrbit 𝒢) : d.rev.src = d.tgt := Quotient.inductionOn d fun _ ↦ rfl

@[simp, grind =]
theorem tgt_rev (d : DirectedEdgeOrbit 𝒢) : d.rev.tgt = d.src := Quotient.inductionOn d fun _ ↦ rfl

/-- Because $\theta$ acts freely on edges of $G$, no directed edge orbit is reversed by $\Gamma$.
-/
theorem rev_ne_self (d : DirectedEdgeOrbit 𝒢) : d.rev ≠ d := by
  refine Quotient.inductionOn d fun ⟨⟨v, w⟩, h⟩ heq ↦ ?_
  rcases Quotient.exact heq with ⟨γ, h₁, h₂⟩
  change 𝒢.θ (Multiplicative.ofAdd γ) v = w at h₁
  change 𝒢.θ (Multiplicative.ofAdd γ) w = v at h₂
  have hγ : γ = 0 := by
    by_contra hne; exact 𝒢.free_edge γ hne h (by rw [h₁, h₂, Sym2.eq_swap])
  subst hγ; rw [theta_zero] at h₁; exact G.ne_of_adj h h₁

/-- Canonical 2-to-1 projection from directed edge orbits to undirected edge orbits. -/
def toEdgeOrbit : DirectedEdgeOrbit 𝒢 → EdgeOrbit 𝒢 :=
  Quotient.lift (fun d ↦ Quotient.mk (edgeOrbitSetoid 𝒢) ⟨s(d.1.1, d.1.2), d.2⟩)
    fun d₁ d₂ ⟨γ, h₁, h₂⟩ ↦ Quotient.sound ⟨γ, show s(𝒢.θ _ d₂.1.1, 𝒢.θ _ d₂.1.2) =
      s(d₁.1.1, d₁.1.2) by rw [h₁, h₂]⟩

@[simp, grind =]
theorem toEdgeOrbit_mk (𝒢 : SymmetricFramework Γ G X Y) (d : DirectedEdge G) :
    toEdgeOrbit (Quotient.mk (directedEdgeOrbitSetoid 𝒢) d) =
      Quotient.mk (edgeOrbitSetoid 𝒢) ⟨s(d.1.1, d.1.2), d.2⟩ := by rfl

@[simp, grind =]
theorem toEdgeOrbit_rev (d : DirectedEdgeOrbit 𝒢) : d.rev.toEdgeOrbit = d.toEdgeOrbit := by
  refine Quotient.inductionOn d fun ⟨⟨v, w⟩, h⟩ ↦ Quotient.sound ⟨0, ?_⟩
  change s(𝒢.θ (Multiplicative.ofAdd 0) v, 𝒢.θ (Multiplicative.ofAdd 0) w) = s(w, v)
  rw [theta_zero, theta_zero, Sym2.eq_swap]

theorem toEdgeOrbit_surjective (𝒢 : SymmetricFramework Γ G X Y) :
    Function.Surjective (toEdgeOrbit (𝒢 := 𝒢)) := fun e ↦
  Quotient.inductionOn e fun ⟨s, hs⟩ ↦
    Sym2.ind (fun v w hs' ↦ ⟨Quotient.mk (directedEdgeOrbitSetoid 𝒢) ⟨(v, w), hs'⟩, rfl⟩) s hs

/-- Two directed edge orbits project to the same undirected edge orbit iff they are equal or
reversals of one another. -/
theorem toEdgeOrbit_eq_iff (d₁ d₂ : DirectedEdgeOrbit 𝒢) :
    d₁.toEdgeOrbit = d₂.toEdgeOrbit ↔ d₁ = d₂ ∨ d₁ = d₂.rev := by
  constructor
  · refine Quotient.inductionOn₂ d₁ d₂ fun ⟨⟨v₁, w₁⟩, h₁⟩ ⟨⟨v₂, w₂⟩, h₂⟩ heq ↦ ?_
    rcases Quotient.exact heq with ⟨γ, hγ⟩
    change s(𝒢.θ (Multiplicative.ofAdd γ) v₂, 𝒢.θ (Multiplicative.ofAdd γ) w₂) = s(v₁, w₁) at hγ
    rcases Sym2.eq_iff.mp hγ with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl (Quotient.sound ⟨γ, hv, hw⟩)
    · exact Or.inr (Quotient.sound ⟨γ, hw, hv⟩)
  · rintro (rfl | rfl)
    · rfl
    · exact toEdgeOrbit_rev d₂

end DirectedEdgeOrbit

/-- Uniqueness of the edge gain: given vertex orbit representatives $\tilde{v} \in [v]$ and a
directed edge orbit $d = [(v, w)]$, there exists a unique $\gamma \in \Gamma$ such that
$(\tilde{v}, \gamma \tilde{w})$ is an edge of $G$ representing $d$. -/
theorem existsUnique_quotientGain {𝒢 : SymmetricFramework Γ G X Y}
    (rep : VertexOrbit 𝒢 → V)
    (hrep : ∀ u : VertexOrbit 𝒢, Quotient.mk (vertexOrbitSetoid 𝒢) (rep u) = u)
    (d : DirectedEdgeOrbit 𝒢) :
    ∃! γ : Γ, ∃ h : G.Adj (rep d.src) (𝒢.θ (Multiplicative.ofAdd γ) (rep d.tgt)),
      Quotient.mk (directedEdgeOrbitSetoid 𝒢)
        ⟨(rep d.src, 𝒢.θ (Multiplicative.ofAdd γ) (rep d.tgt)), h⟩ = d := by
  refine Quotient.inductionOn d fun ⟨⟨v, w⟩, hvw⟩ ↦ ?_
  rcases Quotient.exact (hrep (Quotient.mk (vertexOrbitSetoid 𝒢) v)) with ⟨γ₁, hγ₁⟩
  rcases Quotient.exact (hrep (Quotient.mk (vertexOrbitSetoid 𝒢) w)).symm with ⟨γ₂, hγ₂⟩
  have hadj0 : G.Adj (rep (Quotient.mk (vertexOrbitSetoid 𝒢) v))
      (𝒢.θ (Multiplicative.ofAdd (γ₁ + γ₂)) (rep (Quotient.mk (vertexOrbitSetoid 𝒢) w))) := by
    rw [← hγ₁, theta_add, hγ₂]; exact (𝒢.θ (Multiplicative.ofAdd γ₁)).map_adj_iff.mpr hvw
  have hmk0 : Quotient.mk (directedEdgeOrbitSetoid 𝒢)
      ⟨(rep (Quotient.mk (vertexOrbitSetoid 𝒢) v),
        𝒢.θ (Multiplicative.ofAdd (γ₁ + γ₂)) (rep (Quotient.mk (vertexOrbitSetoid 𝒢) w))),
        hadj0⟩ = Quotient.mk (directedEdgeOrbitSetoid 𝒢) ⟨(v, w), hvw⟩ :=
    Quotient.sound ⟨γ₁, by dsimp only; exact hγ₁, by dsimp only; rw [theta_add, hγ₂]⟩
  refine ⟨γ₁ + γ₂, ⟨hadj0, hmk0⟩, ?_⟩
  rintro γ ⟨hγ, hmk⟩
  rcases Quotient.exact (hmk.trans hmk0.symm) with ⟨δ, hδ₁, hδ₂⟩
  change 𝒢.θ (Multiplicative.ofAdd δ) (rep (Quotient.mk (vertexOrbitSetoid 𝒢) v)) =
    rep (Quotient.mk (vertexOrbitSetoid 𝒢) v) at hδ₁
  have hδ0 : δ = 0 := by by_contra hne; exact 𝒢.free_vert δ hne _ hδ₁
  subst hδ0; dsimp only at hδ₂; rw [theta_zero] at hδ₂
  exact (theta_injective_group 𝒢 hδ₂).symm

/-- Choice of vertex orbit representatives $\tilde{v} \in [v]$ and an orientation of the quotient
graph edges. -/
structure QuotientOrientation (𝒢 : SymmetricFramework Γ G X Y) where
  /-- Representative vertex $\tilde{v} \in [v]$ for each vertex orbit $[v] \in V_0$. -/
  rep : VertexOrbit 𝒢 → V
  /-- Each chosen representative lies in its vertex orbit. -/
  mk_rep : ∀ u : VertexOrbit 𝒢, Quotient.mk (vertexOrbitSetoid 𝒢) (rep u) = u
  /-- Orientation section choosing one directed edge orbit over each undirected edge orbit. -/
  orient : EdgeOrbit 𝒢 → DirectedEdgeOrbit 𝒢
  /-- The chosen directed edge orbit projects back to the undirected edge orbit. -/
  toEdgeOrbit_orient : ∀ e : EdgeOrbit 𝒢, (orient e).toEdgeOrbit = e

namespace QuotientOrientation

variable {𝒢 : SymmetricFramework Γ G X Y}

/-- Canonical choice of representatives and quotient orientation via `Quotient.out`. -/
def canonical (𝒢 : SymmetricFramework Γ G X Y) : QuotientOrientation 𝒢 where
  rep := Quotient.out
  mk_rep := Quotient.out_eq
  orient e := Classical.choose (DirectedEdgeOrbit.toEdgeOrbit_surjective 𝒢 e)
  toEdgeOrbit_orient e := Classical.choose_spec (DirectedEdgeOrbit.toEdgeOrbit_surjective 𝒢 e)

/-- The directed quotient multigraph $G_0 = (V_0, E_0)$ determined by an orientation `o`. -/
def quotientGraph (o : QuotientOrientation 𝒢) :
    DirectedMultigraph (VertexOrbit 𝒢) (EdgeOrbit 𝒢) where
  src e := (o.orient e).src
  tgt e := (o.orient e).tgt

@[simp, grind =]
theorem quotientGraph_src (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    o.quotientGraph.src e = (o.orient e).src := by rfl

@[simp, grind =]
theorem quotientGraph_tgt (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    o.quotientGraph.tgt e = (o.orient e).tgt := by rfl

theorem orient_injective (o : QuotientOrientation 𝒢) : Function.Injective o.orient :=
  Function.LeftInverse.injective o.toEdgeOrbit_orient

theorem orient_ne_rev (o : QuotientOrientation 𝒢) (e₁ e₂ : EdgeOrbit 𝒢) :
    o.orient e₁ ≠ (o.orient e₂).rev := by
  intro heq
  have h12 : e₁ = e₂ := by
    calc e₁ = (o.orient e₁).toEdgeOrbit := (o.toEdgeOrbit_orient e₁).symm
      _ = (o.orient e₂).rev.toEdgeOrbit := congrArg DirectedEdgeOrbit.toEdgeOrbit heq
      _ = (o.orient e₂).toEdgeOrbit := DirectedEdgeOrbit.toEdgeOrbit_rev (o.orient e₂)
      _ = e₂ := o.toEdgeOrbit_orient e₂
  subst h12; exact DirectedEdgeOrbit.rev_ne_self (o.orient e₁) heq.symm

/-- The unique gain $m_{[e]} \in \Gamma$ assigned to each oriented quotient edge $[e] \in E_0$.
-/
def quotientGain (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) : Γ :=
  Classical.choose (existsUnique_quotientGain o.rep o.mk_rep (o.orient e)).exists

/-- The representative edge $(\tilde{v}, m_{[e]} \tilde{w})$ is adjacent in $G$. -/
theorem quotientGain_adj (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    G.Adj (o.rep (o.quotientGraph.src e))
      (𝒢.θ (Multiplicative.ofAdd (o.quotientGain e)) (o.rep (o.quotientGraph.tgt e))) :=
  (Classical.choose_spec (existsUnique_quotientGain o.rep o.mk_rep (o.orient e)).exists).1

/-- The directed representative edge $(\tilde{v}, m_{[e]} \tilde{w})$ lies in `o.orient e`. -/
theorem mk_quotientGain_eq_orient (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    Quotient.mk (directedEdgeOrbitSetoid 𝒢)
      ⟨(o.rep (o.quotientGraph.src e),
        𝒢.θ (Multiplicative.ofAdd (o.quotientGain e)) (o.rep (o.quotientGraph.tgt e))),
        o.quotientGain_adj e⟩ = o.orient e :=
  (Classical.choose_spec (existsUnique_quotientGain o.rep o.mk_rep (o.orient e)).exists).2

/-- The undirected representative edge $\{\tilde{v}, m_{[e]} \tilde{w}\}$ belongs to $[e]$. -/
theorem mk_quotientGain_mem_edgeOrbit (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    Quotient.mk (edgeOrbitSetoid 𝒢)
      ⟨s(o.rep (o.quotientGraph.src e),
        𝒢.θ (Multiplicative.ofAdd (o.quotientGain e)) (o.rep (o.quotientGraph.tgt e))),
        o.quotientGain_adj e⟩ = e := by
  have h := congrArg DirectedEdgeOrbit.toEdgeOrbit (o.mk_quotientGain_eq_orient e)
  simpa [DirectedEdgeOrbit.toEdgeOrbit_mk, o.toEdgeOrbit_orient e] using h

/-- Uniqueness of the edge gain $m_{[e]}$ for a fixed orientation. -/
theorem quotientGain_unique (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) {γ : Γ}
    (h : G.Adj (o.rep (o.quotientGraph.src e))
      (𝒢.θ (Multiplicative.ofAdd γ) (o.rep (o.quotientGraph.tgt e))))
    (hmk : Quotient.mk (directedEdgeOrbitSetoid 𝒢)
      ⟨(o.rep (o.quotientGraph.src e),
        𝒢.θ (Multiplicative.ofAdd γ) (o.rep (o.quotientGraph.tgt e))), h⟩ = o.orient e) :
    γ = o.quotientGain e :=
  (existsUnique_quotientGain o.rep o.mk_rep (o.orient e)).unique ⟨h, hmk⟩
    ⟨o.quotientGain_adj e, o.mk_quotientGain_eq_orient e⟩

/-- The quotient $\Gamma$-gain framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$ associated to
a $\Gamma$-symmetric framework $\mathcal{G}$ and an orientation `o`. -/
def toGainFramework (o : QuotientOrientation 𝒢) :
    GainFramework Γ (VertexOrbit 𝒢) (EdgeOrbit 𝒢)
      (ComplexifiedHilbert X) (ComplexifiedHilbert Y) where
  G₀ := o.quotientGraph
  m := o.quotientGain
  φ e := (𝒢.base.φ (o.quotientGain_adj e)).complexifyL2
  τ := complexifyTau 𝒢.τ

@[simp, grind =]
theorem toGainFramework_G₀ (o : QuotientOrientation 𝒢) :
    o.toGainFramework.G₀ = o.quotientGraph := by rfl

@[simp, grind =]
theorem toGainFramework_m (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    o.toGainFramework.m e = o.quotientGain e := by rfl

@[simp, grind =]
theorem toGainFramework_φ (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) :
    o.toGainFramework.φ e = (𝒢.base.φ (o.quotientGain_adj e)).complexifyL2 := by rfl

@[simp, grind =]
theorem toGainFramework_τ (o : QuotientOrientation 𝒢) :
    o.toGainFramework.τ = complexifyTau 𝒢.τ := by rfl

/-- Parallel quotient edges with the same orientation carry distinct gains. -/
theorem quotientGain_ne_of_parallel (o : QuotientOrientation 𝒢) {e₁ e₂ : EdgeOrbit 𝒢}
    (hne : e₁ ≠ e₂) (hsrc : o.quotientGraph.src e₁ = o.quotientGraph.src e₂)
    (htgt : o.quotientGraph.tgt e₁ = o.quotientGraph.tgt e₂) :
    o.quotientGain e₁ ≠ o.quotientGain e₂ := by
  intro hgain
  have heq_dir : o.orient e₁ = o.orient e₂ := by
    rw [← o.mk_quotientGain_eq_orient e₁, ← o.mk_quotientGain_eq_orient e₂]
    refine Quotient.sound ⟨0, ?_, ?_⟩
    · dsimp only; rw [theta_zero, hsrc]
    · dsimp only; rw [theta_zero, hgain, htgt]
  exact hne (o.orient_injective heq_dir)

/-- Every loop in the quotient graph $G_0$ carries a nonzero gain. -/
theorem quotientGain_ne_zero_of_loop (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢)
    (hloop : o.quotientGraph.src e = o.quotientGraph.tgt e) : o.quotientGain e ≠ 0 := by
  intro hzero; have hadj := o.quotientGain_adj e
  rw [hzero, theta_zero, hloop] at hadj; exact G.loopless.irrefl _ hadj

/-- Anti-parallel non-cancellation: if two quotient edges have opposite orientations, their gains
cannot sum to $0$ (in particular, no loop can have an order-2 gain). -/
theorem quotientGain_add_ne_zero_of_opposite (o : QuotientOrientation 𝒢) {e₁ e₂ : EdgeOrbit 𝒢}
    (h12 : o.quotientGraph.src e₁ = o.quotientGraph.tgt e₂)
    (h21 : o.quotientGraph.tgt e₁ = o.quotientGraph.src e₂) :
    o.quotientGain e₁ + o.quotientGain e₂ ≠ 0 := by
  intro hsum
  have hrev : o.orient e₁ = (o.orient e₂).rev := by
    rw [← o.mk_quotientGain_eq_orient e₁, ← o.mk_quotientGain_eq_orient e₂,
      DirectedEdgeOrbit.rev_mk]
    refine Quotient.sound ⟨o.quotientGain e₁, ?_, ?_⟩
    · dsimp only; rw [← theta_add, hsum, theta_zero, h12]
    · dsimp only; rw [h21]
  exact o.orient_ne_rev e₁ e₂ hrev

/-- Every loop edge in $G_0$ satisfies $m_{[e]} + m_{[e]} \neq 0$. -/
theorem quotientGain_add_self_ne_zero_of_loop (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢)
    (hloop : o.quotientGraph.src e = o.quotientGraph.tgt e) :
    o.quotientGain e + o.quotientGain e ≠ 0 :=
  o.quotientGain_add_ne_zero_of_opposite hloop hloop.symm

/-- Every loop edge in $G_0$ satisfies $2 m_{[e]} \neq 0$. -/
theorem two_nsmul_quotientGain_ne_zero_of_loop (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢)
    (hloop : o.quotientGraph.src e = o.quotientGraph.tgt e) :
    2 • o.quotientGain e ≠ 0 := by
  rw [two_nsmul]; exact o.quotientGain_add_self_ne_zero_of_loop e hloop

end QuotientOrientation

/-- Every $\Gamma$-symmetric framework admits a `QuotientOrientation`. -/
theorem nonempty_quotientOrientation (𝒢 : SymmetricFramework Γ G X Y) :
    Nonempty (QuotientOrientation 𝒢) := ⟨QuotientOrientation.canonical 𝒢⟩

/-- Convenience projection building the quotient $\Gamma$-gain framework from `𝒢` and `o`. -/
abbrev SymmetricFramework.toGainFramework (𝒢 : SymmetricFramework Γ G X Y)
    (o : QuotientOrientation 𝒢) :
    GainFramework Γ (VertexOrbit 𝒢) (EdgeOrbit 𝒢)
      (ComplexifiedHilbert X) (ComplexifiedHilbert Y) := o.toGainFramework

end QuotientConstruction

/-! ### Section 3.2: Covering graph construction, reconstruction, and uniqueness -/

section CoveringGraph

section CoveringDef

variable {Γ V₀ E₀ : Type*} [AddCommGroup Γ]

/-- The covering simple graph $G = (V_0 \times \Gamma, E)$ of a $\Gamma$-gain graph $(G_0, m)$
whose loops have nonzero gains. -/
def coveringGraph (G₀ : DirectedMultigraph V₀ E₀) (m : E₀ → Γ)
    (hloop : ∀ e : E₀, G₀.src e = G₀.tgt e → m e ≠ 0) : SimpleGraph (V₀ × Γ) where
  Adj p q :=
    (∃ e : E₀, G₀.src e = p.1 ∧ G₀.tgt e = q.1 ∧ q.2 = p.2 + m e) ∨
      (∃ e : E₀, G₀.src e = q.1 ∧ G₀.tgt e = p.1 ∧ p.2 = q.2 + m e)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨e, hs, ht, hm⟩ | ⟨e, hs, ht, hm⟩
    · exact hloop e (hs.trans ht.symm) (by simpa using hm.symm)
    · exact hloop e (hs.trans ht.symm) (by simpa using hm.symm)⟩

theorem coveringGraph_adj_iff (G₀ : DirectedMultigraph V₀ E₀) (m : E₀ → Γ)
    (hloop : ∀ e : E₀, G₀.src e = G₀.tgt e → m e ≠ 0) (p q : V₀ × Γ) :
    (coveringGraph G₀ m hloop).Adj p q ↔
      (∃ e : E₀, G₀.src e = p.1 ∧ G₀.tgt e = q.1 ∧ q.2 = p.2 + m e) ∨
        (∃ e : E₀, G₀.src e = q.1 ∧ G₀.tgt e = p.1 ∧ p.2 = q.2 + m e) := by rfl

/-- Canonical translation action $\gamma' \cdot (v, \gamma) = (v, \gamma' + \gamma)$ on the
covering graph. -/
def coveringTheta (G₀ : DirectedMultigraph V₀ E₀) (m : E₀ → Γ)
    (hloop : ∀ e : E₀, G₀.src e = G₀.tgt e → m e ≠ 0) :
    Multiplicative Γ →* (coveringGraph G₀ m hloop ≃g coveringGraph G₀ m hloop) where
  toFun g :=
    { toFun := fun p ↦ (p.1, g.toAdd + p.2)
      invFun := fun p ↦ (p.1, -g.toAdd + p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_rel_iff' := fun {p q} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        simp only [coveringGraph_adj_iff, add_assoc, add_left_cancel_iff] }
  map_one' := by ext p <;> simp
  map_mul' _ _ := by ext p <;> simp [toAdd_mul, add_assoc]

@[simp, grind =]
theorem coveringTheta_apply (G₀ : DirectedMultigraph V₀ E₀) (m : E₀ → Γ)
    (hloop : ∀ e : E₀, G₀.src e = G₀.tgt e → m e ≠ 0) (γ : Γ) (p : V₀ × Γ) :
    coveringTheta G₀ m hloop (Multiplicative.ofAdd γ) p = (p.1, γ + p.2) := by rfl

/-- The covering translation action is unconditionally free on vertices. -/
theorem coveringTheta_free_vert (G₀ : DirectedMultigraph V₀ E₀) (m : E₀ → Γ)
    (hloop : ∀ e : E₀, G₀.src e = G₀.tgt e → m e ≠ 0) (γ : Γ) (hγ : γ ≠ 0) (p : V₀ × Γ) :
    coveringTheta G₀ m hloop (Multiplicative.ofAdd γ) p ≠ p := fun heq ↦
  hγ (by simpa using congrArg Prod.snd heq)

/-- The covering translation action is free on undirected edges whenever no loop has an order-2
gain ($m_e + m_e \neq 0$). -/
theorem coveringTheta_free_edge (G₀ : DirectedMultigraph V₀ E₀) (m : E₀ → Γ)
    (hloop : ∀ e : E₀, G₀.src e = G₀.tgt e → m e ≠ 0)
    (hloop2 : ∀ e : E₀, G₀.src e = G₀.tgt e → m e + m e ≠ 0)
    (γ : Γ) (hγ : γ ≠ 0) {p q : V₀ × Γ} (hadj : (coveringGraph G₀ m hloop).Adj p q) :
    s(coveringTheta G₀ m hloop (Multiplicative.ofAdd γ) p,
      coveringTheta G₀ m hloop (Multiplicative.ofAdd γ) q) ≠ s(p, q) := by
  intro hs
  rcases Sym2.eq_iff.mp hs with ⟨hp, _⟩ | ⟨hpq, hqp⟩
  · exact coveringTheta_free_vert G₀ m hloop γ hγ p hp
  · rcases p with ⟨v₁, γ₁⟩; rcases q with ⟨v₂, γ₂⟩
    rw [coveringTheta_apply] at hpq hqp
    rcases Prod.mk.inj hpq with ⟨h1, h2⟩
    rcases Prod.mk.inj hqp with ⟨_, h3⟩
    have h2γ : γ + γ = 0 := by
      have : γ + (γ + γ₁) = γ₁ := by rw [h2, h3]
      rw [← add_assoc] at this; simpa using this
    rcases hadj with ⟨e, hse, hte, hm⟩ | ⟨e, hse, hte, hm⟩
    · have hme : m e = γ := add_left_cancel (by rw [← hm, ← h2, add_comm])
      exact hloop2 e (by rw [hse, hte, h1]) (by rw [hme, h2γ])
    · have hme : m e = γ := add_left_cancel (by rw [← hm, ← h3, add_comm])
      exact hloop2 e (by rw [hse, hte, h1]) (by rw [hme, h2γ])

end CoveringDef

section Reconstruction

variable {Γ V X Y : Type*} [AddCommGroup Γ] {G : SimpleGraph V}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Every vertex $v \in V$ has a unique group coordinate $\gamma \in \Gamma$ relative to the
chosen representative of its orbit $[v]$. -/
theorem QuotientOrientation.existsUnique_coveringCoord {𝒢 : SymmetricFramework Γ G X Y}
    (o : QuotientOrientation 𝒢) (v : V) :
    ∃! γ : Γ, 𝒢.θ (Multiplicative.ofAdd γ)
      (o.rep (Quotient.mk (vertexOrbitSetoid 𝒢) v)) = v := by
  rcases Quotient.exact (o.mk_rep (Quotient.mk (vertexOrbitSetoid 𝒢) v)).symm with ⟨γ, hγ⟩
  exact ⟨γ, hγ, fun _ hγ' ↦ theta_injective_group 𝒢 (hγ'.trans hγ.symm)⟩

/-- Covering-graph reconstruction: for any $\Gamma$-symmetric framework $\mathcal{G}$ and
orientation $o$, the covering graph of $(G_0, m)$ is $\Gamma$-equivariantly isomorphic to $G$ via
$(u, \gamma) \mapsto \gamma \tilde{u}$. -/
def QuotientOrientation.coveringGraphEquiv {𝒢 : SymmetricFramework Γ G X Y}
    (o : QuotientOrientation 𝒢) :
    coveringGraph o.quotientGraph o.quotientGain o.quotientGain_ne_zero_of_loop ≃g G where
  toFun p := 𝒢.θ (Multiplicative.ofAdd p.2) (o.rep p.1)
  invFun v := (Quotient.mk (vertexOrbitSetoid 𝒢) v,
    Classical.choose (o.existsUnique_coveringCoord v).exists)
  left_inv := fun ⟨u, γ⟩ ↦ by
    have hu : Quotient.mk (vertexOrbitSetoid 𝒢) (𝒢.θ (Multiplicative.ofAdd γ) (o.rep u)) = u := by
      rw [vertexOrbit_mk_theta, o.mk_rep]
    ext
    · exact hu
    · let γ' := Classical.choose
        (o.existsUnique_coveringCoord (𝒢.θ (Multiplicative.ofAdd γ) (o.rep u))).exists
      have hspec : 𝒢.θ (Multiplicative.ofAdd γ')
          (o.rep (Quotient.mk (vertexOrbitSetoid 𝒢) (𝒢.θ (Multiplicative.ofAdd γ) (o.rep u)))) =
          𝒢.θ (Multiplicative.ofAdd γ) (o.rep u) :=
        Classical.choose_spec
          (o.existsUnique_coveringCoord (𝒢.θ (Multiplicative.ofAdd γ) (o.rep u))).exists
      rw [hu] at hspec; exact theta_injective_group 𝒢 hspec
  right_inv v := Classical.choose_spec (o.existsUnique_coveringCoord v).exists
  map_rel_iff' {p q} := by
    rcases p with ⟨u₁, γ₁⟩; rcases q with ⟨u₂, γ₂⟩
    dsimp only [Equiv.coe_fn_mk]
    constructor
    · intro hadj
      let d : DirectedEdgeOrbit 𝒢 := Quotient.mk (directedEdgeOrbitSetoid 𝒢)
        ⟨(𝒢.θ (Multiplicative.ofAdd γ₁) (o.rep u₁),
          𝒢.θ (Multiplicative.ofAdd γ₂) (o.rep u₂)), hadj⟩
      let e : EdgeOrbit 𝒢 := d.toEdgeOrbit
      rcases (DirectedEdgeOrbit.toEdgeOrbit_eq_iff d (o.orient e)).mp
          (o.toEdgeOrbit_orient e).symm with hd | hd
      · have hsrc : o.quotientGraph.src e = u₁ := by
          rw [o.quotientGraph_src, ← hd, DirectedEdgeOrbit.src_mk, vertexOrbit_mk_theta, o.mk_rep]
        have htgt : o.quotientGraph.tgt e = u₂ := by
          rw [o.quotientGraph_tgt, ← hd, DirectedEdgeOrbit.tgt_mk, vertexOrbit_mk_theta, o.mk_rep]
        have hadj' : G.Adj (o.rep (o.quotientGraph.src e))
            (𝒢.θ (Multiplicative.ofAdd (γ₂ - γ₁)) (o.rep (o.quotientGraph.tgt e))) := by
          rw [hsrc, htgt]
          have hshift := (𝒢.θ (Multiplicative.ofAdd (-γ₁))).map_adj_iff.mpr hadj
          rw [theta_neg_apply, ← theta_add, show -γ₁ + γ₂ = γ₂ - γ₁ by abel] at hshift
          exact hshift
        have hmk' : Quotient.mk (directedEdgeOrbitSetoid 𝒢)
            ⟨(o.rep (o.quotientGraph.src e),
              𝒢.θ (Multiplicative.ofAdd (γ₂ - γ₁)) (o.rep (o.quotientGraph.tgt e))),
              hadj'⟩ = o.orient e := by
          rw [← hd]; refine Quotient.sound ⟨-γ₁, ?_, ?_⟩
          · dsimp only; rw [theta_neg_apply, hsrc]
          · dsimp only; rw [← theta_add, htgt, sub_eq_add_neg, add_comm]
        exact Or.inl ⟨e, hsrc, htgt, eq_add_of_sub_eq' (o.quotientGain_unique e hadj' hmk')⟩
      · have hd' : d.rev = o.orient e := by rw [hd, DirectedEdgeOrbit.rev_rev]
        have hsrc : o.quotientGraph.src e = u₂ := by
          rw [o.quotientGraph_src, ← hd', DirectedEdgeOrbit.src_rev, DirectedEdgeOrbit.tgt_mk,
            vertexOrbit_mk_theta, o.mk_rep]
        have htgt : o.quotientGraph.tgt e = u₁ := by
          rw [o.quotientGraph_tgt, ← hd', DirectedEdgeOrbit.tgt_rev, DirectedEdgeOrbit.src_mk,
            vertexOrbit_mk_theta, o.mk_rep]
        have hadj' : G.Adj (o.rep (o.quotientGraph.src e))
            (𝒢.θ (Multiplicative.ofAdd (γ₁ - γ₂)) (o.rep (o.quotientGraph.tgt e))) := by
          rw [hsrc, htgt]
          have hshift := (𝒢.θ (Multiplicative.ofAdd (-γ₂))).map_adj_iff.mpr hadj.symm
          rw [theta_neg_apply, ← theta_add, show -γ₂ + γ₁ = γ₁ - γ₂ by abel] at hshift
          exact hshift
        have hmk' : Quotient.mk (directedEdgeOrbitSetoid 𝒢)
            ⟨(o.rep (o.quotientGraph.src e),
              𝒢.θ (Multiplicative.ofAdd (γ₁ - γ₂)) (o.rep (o.quotientGraph.tgt e))),
              hadj'⟩ = o.orient e := by
          rw [← hd', DirectedEdgeOrbit.rev_mk]; refine Quotient.sound ⟨-γ₂, ?_, ?_⟩
          · dsimp only; rw [theta_neg_apply, hsrc]
          · dsimp only; rw [← theta_add, htgt, sub_eq_add_neg, add_comm]
        exact Or.inr ⟨e, hsrc, htgt, eq_add_of_sub_eq' (o.quotientGain_unique e hadj' hmk')⟩
    · rintro (⟨e, hsrc, htgt, hm⟩ | ⟨e, hsrc, htgt, hm⟩)
      · have h0 := (𝒢.θ (Multiplicative.ofAdd γ₁)).map_adj_iff.mpr (o.quotientGain_adj e)
        rw [hsrc, htgt, ← theta_add, ← hm] at h0; exact h0
      · have h0 := (𝒢.θ (Multiplicative.ofAdd γ₂)).map_adj_iff.mpr (o.quotientGain_adj e)
        rw [hsrc, htgt, ← theta_add, ← hm] at h0; exact h0.symm

@[simp, grind =]
theorem QuotientOrientation.coveringGraphEquiv_apply {𝒢 : SymmetricFramework Γ G X Y}
    (o : QuotientOrientation 𝒢) (p : VertexOrbit 𝒢 × Γ) :
    o.coveringGraphEquiv p = 𝒢.θ (Multiplicative.ofAdd p.2) (o.rep p.1) := by rfl

/-- The covering-graph reconstruction isomorphism intertwines the covering translation action and
the original symmetry action $\theta$. -/
theorem QuotientOrientation.coveringGraphEquiv_equivariant {𝒢 : SymmetricFramework Γ G X Y}
    (o : QuotientOrientation 𝒢) (γ : Γ) (p : VertexOrbit 𝒢 × Γ) :
    o.coveringGraphEquiv
        (coveringTheta o.quotientGraph o.quotientGain o.quotientGain_ne_zero_of_loop
          (Multiplicative.ofAdd γ) p) =
      𝒢.θ (Multiplicative.ofAdd γ) (o.coveringGraphEquiv p) := by
  rw [coveringTheta_apply, coveringGraphEquiv_apply, coveringGraphEquiv_apply, theta_add]

private lemma realFramework_φ_congr {V₁ : Type*} {G₁ : SimpleGraph V₁}
    (F : RealFramework G₁ X Y) {a b c d : V₁} (hac : a = c) (hbd : b = d)
    (h1 : G₁.Adj a b) (h2 : G₁.Adj c d) : F.φ h1 = F.φ h2 := by
  subst hac; subst hbd; rfl

/-- Edge-functional reconstruction along a positively oriented covering edge. -/
theorem QuotientOrientation.base_φ_eq_of_covering {𝒢 : SymmetricFramework Γ G X Y}
    (o : QuotientOrientation 𝒢) (e : EdgeOrbit 𝒢) (γ : Γ)
    (h : G.Adj (o.coveringGraphEquiv (o.quotientGraph.src e, γ))
      (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ + o.quotientGain e))) :
    𝒢.base.φ h = (𝒢.base.φ (o.quotientGain_adj e)).comp
      (realDτ 𝒢.τ (Multiplicative.ofAdd (-γ))).toContinuousLinearEquiv.toContinuousLinearMap := by
  have h1 : G.Adj (𝒢.θ (Multiplicative.ofAdd γ) (o.rep (o.quotientGraph.src e)))
      (𝒢.θ (Multiplicative.ofAdd γ)
        (𝒢.θ (Multiplicative.ofAdd (o.quotientGain e)) (o.rep (o.quotientGraph.tgt e)))) :=
    (𝒢.θ (Multiplicative.ofAdd γ)).map_adj_iff.mpr (o.quotientGain_adj e)
  rw [realFramework_φ_congr 𝒢.base (o.coveringGraphEquiv_apply _)
    ((o.coveringGraphEquiv_apply _).trans (theta_add 𝒢 γ (o.quotientGain e) _)) h h1]
  exact 𝒢.equivariant γ (o.quotientGain_adj e)

/-- Uniqueness of the covering framework: two $\Gamma$-symmetric frameworks with the same spatial
representation $\tau$ whose quotient $\Gamma$-gain frameworks are isomorphic are
$\Gamma$-equivariantly isomorphic (intertwining both graph adjacency and edge operators). -/
theorem coveringFramework_unique {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (𝒢₁ : SymmetricFramework Γ G₁ X Y) (𝒢₂ : SymmetricFramework Γ G₂ X Y)
    (o₁ : QuotientOrientation 𝒢₁) (o₂ : QuotientOrientation 𝒢₂)
    (eV : VertexOrbit 𝒢₁ ≃ VertexOrbit 𝒢₂) (eE : EdgeOrbit 𝒢₁ ≃ EdgeOrbit 𝒢₂)
    (hsrc : ∀ e, o₂.quotientGraph.src (eE e) = eV (o₁.quotientGraph.src e))
    (htgt : ∀ e, o₂.quotientGraph.tgt (eE e) = eV (o₁.quotientGraph.tgt e))
    (hm : ∀ e, o₂.quotientGain (eE e) = o₁.quotientGain e)
    (hφ : ∀ e, o₂.toGainFramework.φ (eE e) = o₁.toGainFramework.φ e)
    (hτ : 𝒢₂.τ = 𝒢₁.τ) :
    ∃ Ψ : G₁ ≃g G₂,
      (∀ (γ : Γ) (v : V₁),
        Ψ (𝒢₁.θ (Multiplicative.ofAdd γ) v) = 𝒢₂.θ (Multiplicative.ofAdd γ) (Ψ v)) ∧
      (∀ {v w : V₁} (h : G₁.Adj v w),
        𝒢₂.base.φ (Ψ.map_adj_iff.mpr h) = 𝒢₁.base.φ h) := by
  let mid : coveringGraph o₁.quotientGraph o₁.quotientGain o₁.quotientGain_ne_zero_of_loop ≃g
      coveringGraph o₂.quotientGraph o₂.quotientGain o₂.quotientGain_ne_zero_of_loop :=
    { toFun := fun p ↦ (eV p.1, p.2)
      invFun := fun p ↦ (eV.symm p.1, p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_rel_iff' := fun {p q} ↦ by
        dsimp only [Equiv.coe_fn_mk]; simp only [coveringGraph_adj_iff]
        constructor
        · rintro (⟨e₂, hs, ht, hg⟩ | ⟨e₂, hs, ht, hg⟩)
          · exact Or.inl ⟨eE.symm e₂,
              eV.injective (by rw [← hsrc, Equiv.apply_symm_apply, hs]),
              eV.injective (by rw [← htgt, Equiv.apply_symm_apply, ht]),
              by rw [← hm (eE.symm e₂), Equiv.apply_symm_apply]; exact hg⟩
          · exact Or.inr ⟨eE.symm e₂,
              eV.injective (by rw [← hsrc, Equiv.apply_symm_apply, hs]),
              eV.injective (by rw [← htgt, Equiv.apply_symm_apply, ht]),
              by rw [← hm (eE.symm e₂), Equiv.apply_symm_apply]; exact hg⟩
        · rintro (⟨e₁, hs, ht, hg⟩ | ⟨e₁, hs, ht, hg⟩)
          · exact Or.inl ⟨eE e₁, by rw [hsrc, hs], by rw [htgt, ht], by rw [hm, hg]⟩
          · exact Or.inr ⟨eE e₁, by rw [hsrc, hs], by rw [htgt, ht], by rw [hm, hg]⟩ }
  let Ψ : G₁ ≃g G₂ := (o₁.coveringGraphEquiv.symm.trans mid).trans o₂.coveringGraphEquiv
  have hΨ_cov : ∀ (u : VertexOrbit 𝒢₁) (γ : Γ),
      Ψ (o₁.coveringGraphEquiv (u, γ)) = o₂.coveringGraphEquiv (eV u, γ) := fun u γ ↦ by
    change o₂.coveringGraphEquiv (mid (o₁.coveringGraphEquiv.symm
      (o₁.coveringGraphEquiv (u, γ)))) = _
    rw [RelIso.symm_apply_apply]; rfl
  have hφ_real : ∀ e : EdgeOrbit 𝒢₁,
      𝒢₂.base.φ (o₂.quotientGain_adj (eE e)) = 𝒢₁.base.φ (o₁.quotientGain_adj e) := fun e ↦ by
    ext x
    have hcx := DFunLike.congr_fun (hφ e) (WithLp.toLp 2 (Complexification.ofReal x))
    simp only [QuotientOrientation.toGainFramework_φ,
      ContinuousLinearMap.complexifyL2_toLp_ofReal] at hcx
    simpa using congrArg (fun z : ComplexifiedHilbert Y ↦ z.ofLp.re) hcx
  refine ⟨Ψ, ?_, ?_⟩
  · intro γ v
    obtain ⟨⟨u, δ⟩, rfl⟩ := o₁.coveringGraphEquiv.surjective v
    have hshift : 𝒢₁.θ (Multiplicative.ofAdd γ) (o₁.coveringGraphEquiv (u, δ)) =
        o₁.coveringGraphEquiv (u, γ + δ) := by
      rw [QuotientOrientation.coveringGraphEquiv_apply,
        QuotientOrientation.coveringGraphEquiv_apply, theta_add]
    rw [hshift, hΨ_cov, hΨ_cov, QuotientOrientation.coveringGraphEquiv_apply,
      QuotientOrientation.coveringGraphEquiv_apply, theta_add]
  · intro v w h
    obtain ⟨⟨u₁, γ₁⟩, rfl⟩ := o₁.coveringGraphEquiv.surjective v
    obtain ⟨⟨u₂, γ₂⟩, rfl⟩ := o₁.coveringGraphEquiv.surjective w
    rcases o₁.coveringGraphEquiv.map_rel_iff.mp h with ⟨e, hse, hte, hg⟩ | ⟨e, hse, hte, hg⟩
    · subst hse; subst hte; subst hg
      have h2adj : G₂.Adj (o₂.coveringGraphEquiv (o₂.quotientGraph.src (eE e), γ₁))
          (o₂.coveringGraphEquiv (o₂.quotientGraph.tgt (eE e), γ₁ + o₂.quotientGain (eE e))) := by
        rw [hsrc, htgt, hm, ← hΨ_cov, ← hΨ_cov]; exact Ψ.map_adj_iff.mpr h
      rw [realFramework_φ_congr 𝒢₂.base (by rw [hΨ_cov, ← hsrc])
        (by rw [hΨ_cov, ← htgt, ← hm]) (Ψ.map_adj_iff.mpr h) h2adj,
        o₂.base_φ_eq_of_covering (eE e) γ₁ h2adj, o₁.base_φ_eq_of_covering e γ₁ h,
        hφ_real e, hτ]
    · subst hse; subst hte; subst hg
      have h2adj : G₂.Adj (o₂.coveringGraphEquiv (o₂.quotientGraph.src (eE e), γ₂))
          (o₂.coveringGraphEquiv (o₂.quotientGraph.tgt (eE e), γ₂ + o₂.quotientGain (eE e))) := by
        rw [hsrc, htgt, hm, ← hΨ_cov, ← hΨ_cov]; exact (Ψ.map_adj_iff.mpr h).symm
      have hneg1 : 𝒢₁.base.φ h = -𝒢₁.base.φ h.symm := by rw [𝒢₁.base.φ_symm h, neg_neg]
      have hneg2 : 𝒢₂.base.φ (Ψ.map_adj_iff.mpr h) = -𝒢₂.base.φ (Ψ.map_adj_iff.mpr h).symm := by
        rw [𝒢₂.base.φ_symm (Ψ.map_adj_iff.mpr h), neg_neg]
      rw [hneg2, realFramework_φ_congr 𝒢₂.base (by rw [hΨ_cov, ← hsrc])
        (by rw [hΨ_cov, ← htgt, ← hm]) (Ψ.map_adj_iff.mpr h).symm h2adj,
        o₂.base_φ_eq_of_covering (eE e) γ₂ h2adj, hneg1,
        o₁.base_φ_eq_of_covering e γ₂ h.symm, hφ_real e, hτ]

end Reconstruction

end CoveringGraph

/-! ### Remark 3.3 and covering-framework flex equivalence -/

section RealImagAndCoveringFlex

section RealImagVec

variable {Γ V₀ X : Type*} [TopologicalSpace Γ] [DiscreteTopology Γ] [Fintype V₀]
variable [NormedAddCommGroup X]

private lemma norm_re_le_complexified (z : ComplexifiedHilbert X) : ‖z.ofLp.re‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [WithLp.complexification_norm_sq_eq]; linarith [sq_nonneg ‖z.ofLp.im‖])
    (norm_nonneg z)

private lemma norm_im_le_complexified (z : ComplexifiedHilbert X) : ‖z.ofLp.im‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [WithLp.complexification_norm_sq_eq]; linarith [sq_nonneg ‖z.ofLp.re‖])
    (norm_nonneg z)

private lemma norm_piLp2_ofReal_le (p : ComplexifiedHilbert X → X)
    (hp : ∀ z, ‖p z‖ ≤ ‖z‖) (v : PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    ‖WithLp.toLp 2 (fun w : V₀ ↦ WithLp.toLp 2 (Complexification.ofReal (p (v w))))‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  simp only [WithLp.complexification_norm_toLp_ofReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hp (v w)) 2

/-- Coordinatewise real part $\mathrm{Re}\, f \in \ell^\infty(\Gamma, X_{\mathbb{C}}^{V_0})$. -/
def realPartVec (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun γ ↦ WithLp.toLp 2 fun w ↦ WithLp.toLp 2 (Complexification.ofReal (f γ w).ofLp.re))
    ‖f‖ (fun γ ↦ (norm_piLp2_ofReal_le (fun z ↦ z.ofLp.re) norm_re_le_complexified (f γ)).trans
      (f.norm_coe_le_norm γ))

/-- Coordinatewise imaginary part
$\mathrm{Im}\, f \in \ell^\infty(\Gamma, X_{\mathbb{C}}^{V_0})$. -/
def imagPartVec (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun γ ↦ WithLp.toLp 2 fun w ↦ WithLp.toLp 2 (Complexification.ofReal (f γ w).ofLp.im))
    ‖f‖ (fun γ ↦ (norm_piLp2_ofReal_le (fun z ↦ z.ofLp.im) norm_im_le_complexified (f γ)).trans
      (f.norm_coe_le_norm γ))

theorem realPartVec_def (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) (γ : Γ) :
    realPartVec f γ =
      WithLp.toLp 2 fun w ↦ WithLp.toLp 2 (Complexification.ofReal (f γ w).ofLp.re) := by rfl

theorem imagPartVec_def (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) (γ : Γ) :
    imagPartVec f γ =
      WithLp.toLp 2 fun w ↦ WithLp.toLp 2 (Complexification.ofReal (f γ w).ofLp.im) := by rfl

@[simp, grind =]
theorem realPartVec_apply (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) (γ : Γ) (w : V₀) :
    realPartVec f γ w = WithLp.toLp 2 (Complexification.ofReal (f γ w).ofLp.re) := by rfl

@[simp, grind =]
theorem imagPartVec_apply (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) (γ : Γ) (w : V₀) :
    imagPartVec f γ w = WithLp.toLp 2 (Complexification.ofReal (f γ w).ofLp.im) := by rfl

@[simp]
theorem realPartVec_zero :
    realPartVec (0 : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) = 0 := by
  ext γ w; apply WithLp.ofLp_injective 2; ext <;> simp

@[simp]
theorem imagPartVec_zero :
    imagPartVec (0 : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) = 0 := by
  ext γ w; apply WithLp.ofLp_injective 2; ext <;> simp

theorem norm_realPartVec_le (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    ‖realPartVec f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun γ ↦
    (norm_piLp2_ofReal_le (fun z ↦ z.ofLp.re) norm_re_le_complexified (f γ)).trans
      (f.norm_coe_le_norm γ)

theorem norm_imagPartVec_le (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    ‖imagPartVec f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun γ ↦
    (norm_piLp2_ofReal_le (fun z ↦ z.ofLp.im) norm_im_le_complexified (f γ)).trans
      (f.norm_coe_le_norm γ)

/-- Decomposition $f = \mathrm{Re}\, f + i\,\mathrm{Im}\, f$ in
$\ell^\infty(\Gamma, X_{\mathbb{C}}^{V_0})$. -/
theorem eq_realPartVec_add_I_smul_imagPartVec [InnerProductSpace ℝ X]
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    f = realPartVec f + Complex.I • imagPartVec f := by
  ext γ w; apply WithLp.ofLp_injective 2; ext <;> simp

theorem realPartVec_eq_self_iff (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    realPartVec f = f ↔ ∀ (γ : Γ) (w : V₀), (f γ w).ofLp.im = 0 := by
  constructor
  · intro h γ w
    simpa using (congrArg (fun g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X) ↦
      (g γ w).ofLp.im) h).symm
  · intro h; ext γ w; apply WithLp.ofLp_injective 2; ext <;> simp [h γ w]

end RealImagVec

section Remark33

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable [Fintype V₀] [Fintype E₀]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- For a gain framework arising by complexification of real maps, the gain framework operator
commutes with taking real parts. -/
theorem GainFramework.gainFrameworkOp_realPartVec
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y))
    (φR : E₀ → (X →L[ℝ] Y)) (hφ : ∀ e, 𝒢₀.φ e = (φR e).complexifyL2)
    (τR : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (hτ : 𝒢₀.τ = complexifyTau τR)
    (u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    𝒢₀.gainFrameworkOp (realPartVec u) = realPartVec (𝒢₀.gainFrameworkOp u) := by
  ext γ e; apply WithLp.ofLp_injective 2
  simp only [GainFramework.gainFrameworkOp_apply, realPartVec_apply, hφ e, hτ]
  ext <;> simp

/-- For a gain framework arising by complexification of real maps, the gain framework operator
commutes with taking imaginary parts. -/
theorem GainFramework.gainFrameworkOp_imagPartVec
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y))
    (φR : E₀ → (X →L[ℝ] Y)) (hφ : ∀ e, 𝒢₀.φ e = (φR e).complexifyL2)
    (τR : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (hτ : 𝒢₀.τ = complexifyTau τR)
    (u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    𝒢₀.gainFrameworkOp (imagPartVec u) = imagPartVec (𝒢₀.gainFrameworkOp u) := by
  ext γ e; apply WithLp.ofLp_injective 2
  simp only [GainFramework.gainFrameworkOp_apply, imagPartVec_apply, hφ e, hτ]
  ext <;> simp

/-- For a complexified real gain framework, $u$ is a bounded infinitesimal flex iff both
$\mathrm{Re}\, u$ and $\mathrm{Im}\, u$ are bounded infinitesimal flexes. -/
theorem GainFramework.isBoundedInfinitesimalFlex_iff_realPartVec_and_imagPartVec
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y))
    (φR : E₀ → (X →L[ℝ] Y)) (hφ : ∀ e, 𝒢₀.φ e = (φR e).complexifyL2)
    (τR : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (hτ : 𝒢₀.τ = complexifyTau τR)
    (u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    𝒢₀.IsBoundedInfinitesimalFlex u ↔
      𝒢₀.IsBoundedInfinitesimalFlex (realPartVec u) ∧
        𝒢₀.IsBoundedInfinitesimalFlex (imagPartVec u) := by
  simp only [GainFramework.isBoundedInfinitesimalFlex_iff]
  constructor
  · intro hu
    exact ⟨by rw [𝒢₀.gainFrameworkOp_realPartVec φR hφ τR hτ, hu, realPartVec_zero],
      by rw [𝒢₀.gainFrameworkOp_imagPartVec φR hφ τR hτ, hu, imagPartVec_zero]⟩
  · rintro ⟨hre, him⟩
    rw [eq_realPartVec_add_I_smul_imagPartVec u, map_add, map_smul, hre, him]
    ext γ e; simp

/-- If $u$ is a bounded infinitesimal flex of a complexified real gain framework, then
$\mathrm{Re}\, u$ is also a bounded infinitesimal flex. -/
theorem GainFramework.isBoundedInfinitesimalFlex_realPartVec
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y))
    (φR : E₀ → (X →L[ℝ] Y)) (hφ : ∀ e, 𝒢₀.φ e = (φR e).complexifyL2)
    (τR : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (hτ : 𝒢₀.τ = complexifyTau τR)
    {u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)}
    (hu : 𝒢₀.IsBoundedInfinitesimalFlex u) :
    𝒢₀.IsBoundedInfinitesimalFlex (realPartVec u) :=
  ((𝒢₀.isBoundedInfinitesimalFlex_iff_realPartVec_and_imagPartVec φR hφ τR hτ u).mp hu).1

/-- If $u$ is a bounded infinitesimal flex of a complexified real gain framework, then
$\mathrm{Im}\, u$ is also a bounded infinitesimal flex. -/
theorem GainFramework.isBoundedInfinitesimalFlex_imagPartVec
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y))
    (φR : E₀ → (X →L[ℝ] Y)) (hφ : ∀ e, 𝒢₀.φ e = (φR e).complexifyL2)
    (τR : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (hτ : 𝒢₀.τ = complexifyTau τR)
    {u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)}
    (hu : 𝒢₀.IsBoundedInfinitesimalFlex u) :
    𝒢₀.IsBoundedInfinitesimalFlex (imagPartVec u) :=
  ((𝒢₀.isBoundedInfinitesimalFlex_iff_realPartVec_and_imagPartVec φR hφ τR hτ u).mp hu).2

/-- Real subspace of real-valued (zero imaginary part) bounded infinitesimal flexes of a gain
framework on a complexified Hilbert space. -/
def realBoundedInfinitesimalFlexSubmodule
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y)) :
    Submodule ℝ (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) where
  carrier := {f | 𝒢₀.IsBoundedInfinitesimalFlex f ∧ ∀ (γ : Γ) (w : V₀), (f γ w).ofLp.im = 0}
  zero_mem' := ⟨by simp, fun _ _ ↦ rfl⟩
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨by simp [𝒢₀.isBoundedInfinitesimalFlex_iff.mp h₁.1,
        𝒢₀.isBoundedInfinitesimalFlex_iff.mp h₂.1],
      fun γ w ↦ by simp [h₁.2 γ w, h₂.2 γ w]⟩
  smul_mem' r {f} hf :=
    ⟨by
      rw [GainFramework.isBoundedInfinitesimalFlex_iff,
        show r • f = (r : ℂ) • f by ext γ w; apply WithLp.ofLp_injective 2; ext <;> simp,
        map_smul, 𝒢₀.isBoundedInfinitesimalFlex_iff.mp hf.1]
      ext γ e; simp,
      fun γ w ↦ by simp [hf.2 γ w]⟩

@[simp, grind =]
theorem mem_realBoundedInfinitesimalFlexSubmodule_iff
    (𝒢₀ : GainFramework Γ V₀ E₀ (ComplexifiedHilbert X) (ComplexifiedHilbert Y))
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ ComplexifiedHilbert X)) :
    f ∈ realBoundedInfinitesimalFlexSubmodule 𝒢₀ ↔
      𝒢₀.IsBoundedInfinitesimalFlex f ∧ ∀ (γ : Γ) (w : V₀), (f γ w).ofLp.im = 0 := by rfl

end Remark33

section BoundedRealFlex

variable {V X Y : Type*} {G : SimpleGraph V}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A bounded real infinitesimal flex of $(G, \varphi)$ is a uniformly bounded velocity field
$u : V \to X$ satisfying $\varphi_{v,w}(u_v - u_w) = 0$ on every edge. -/
def IsBoundedRealInfinitesimalFlex (F : RealFramework G X Y) (u : V → X) : Prop :=
  (∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C) ∧ IsRealInfinitesimalFlex F u

theorem isBoundedRealInfinitesimalFlex_def (F : RealFramework G X Y) (u : V → X) :
    IsBoundedRealInfinitesimalFlex F u =
      ((∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C) ∧ IsRealInfinitesimalFlex F u) := by rfl

@[grind =]
theorem isBoundedRealInfinitesimalFlex_iff (F : RealFramework G X Y) (u : V → X) :
    IsBoundedRealInfinitesimalFlex F u ↔
      (∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C) ∧ IsRealInfinitesimalFlex F u := by rfl

/-- Real vector space of bounded real infinitesimal flexes of $(G, \varphi)$. -/
def boundedRealInfinitesimalFlexSubmodule (F : RealFramework G X Y) : Submodule ℝ (V → X) where
  carrier := {u | IsBoundedRealInfinitesimalFlex F u}
  zero_mem' := ⟨⟨0, fun _ ↦ by simp⟩, (realInfinitesimalFlexSubmodule F).zero_mem⟩
  add_mem' {u₁ u₂} h₁ h₂ := by
    rcases h₁ with ⟨⟨C₁, hC₁⟩, hf₁⟩; rcases h₂ with ⟨⟨C₂, hC₂⟩, hf₂⟩
    exact ⟨⟨C₁ + C₂, fun v ↦ (norm_add_le (u₁ v) (u₂ v)).trans (add_le_add (hC₁ v) (hC₂ v))⟩,
      (realInfinitesimalFlexSubmodule F).add_mem hf₁ hf₂⟩
  smul_mem' r {u} hu := by
    rcases hu with ⟨⟨C, hC⟩, hf⟩
    refine ⟨⟨|r| * max C 0, fun v ↦ ?_⟩, (realInfinitesimalFlexSubmodule F).smul_mem r hf⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC v).trans (le_max_left C 0)) (abs_nonneg r)

@[simp, grind =]
theorem mem_boundedRealInfinitesimalFlexSubmodule_iff (F : RealFramework G X Y) (u : V → X) :
    u ∈ boundedRealInfinitesimalFlexSubmodule F ↔ IsBoundedRealInfinitesimalFlex F u := by rfl

end BoundedRealFlex

section CoveringFlexEquiv

variable {Γ V X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ]
variable {G : SimpleGraph V}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {𝒢 : SymmetricFramework Γ G X Y}

/-- Pull back a bounded complexified sequence $f \in \ell^\infty(\Gamma, X_{\mathbb{C}}^{V_0})$ to
a real velocity field on $V$ via its real part and the covering bijection. -/
def QuotientOrientation.lowerRealField (o : QuotientOrientation 𝒢) [Fintype (VertexOrbit 𝒢)]
    (f : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X)) : V → X :=
  fun v ↦ (f (o.coveringGraphEquiv.symm v).2 (o.coveringGraphEquiv.symm v).1).ofLp.re

theorem QuotientOrientation.lowerRealField_def (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)]
    (f : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X)) (v : V) :
    o.lowerRealField f v =
      (f (o.coveringGraphEquiv.symm v).2 (o.coveringGraphEquiv.symm v).1).ofLp.re := by rfl

theorem QuotientOrientation.lowerRealField_coveringGraphEquiv (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)]
    (f : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X))
    (v₀ : VertexOrbit 𝒢) (γ : Γ) :
    o.lowerRealField f (o.coveringGraphEquiv (v₀, γ)) = (f γ v₀).ofLp.re := by
  rw [lowerRealField_def, RelIso.symm_apply_apply]

@[simp, grind =]
theorem QuotientOrientation.lowerRealField_theta (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)]
    (f : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X))
    (γ : Γ) (v₀ : VertexOrbit 𝒢) :
    o.lowerRealField f (𝒢.θ (Multiplicative.ofAdd γ) (o.rep v₀)) = (f γ v₀).ofLp.re := by
  rw [← o.coveringGraphEquiv_apply (v₀, γ), o.lowerRealField_coveringGraphEquiv]

theorem QuotientOrientation.lowerRealField_bounded (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)]
    (f : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X)) :
    ∃ C : ℝ, ∀ v : V, ‖o.lowerRealField f v‖ ≤ C :=
  ⟨‖f‖, fun _ ↦ (norm_re_le_complexified _).trans
    ((PiLp.norm_apply_le _ _).trans (f.norm_coe_le_norm _))⟩

variable [DiscreteTopology Γ]

/-- The real part of any bounded infinitesimal flex of a quotient gain framework is a bounded
infinitesimal flex. -/
theorem QuotientOrientation.isBoundedInfinitesimalFlex_realPartVec (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)]
    {u : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X)}
    (hu : o.toGainFramework.IsBoundedInfinitesimalFlex u) :
    o.toGainFramework.IsBoundedInfinitesimalFlex (realPartVec u) :=
  o.toGainFramework.isBoundedInfinitesimalFlex_realPartVec
    (fun e ↦ 𝒢.base.φ (o.quotientGain_adj e)) (fun _ ↦ rfl) 𝒢.τ rfl hu

/-- The imaginary part of any bounded infinitesimal flex of a quotient gain framework is a bounded
infinitesimal flex. -/
theorem QuotientOrientation.isBoundedInfinitesimalFlex_imagPartVec (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)]
    {u : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X)}
    (hu : o.toGainFramework.IsBoundedInfinitesimalFlex u) :
    o.toGainFramework.IsBoundedInfinitesimalFlex (imagPartVec u) :=
  o.toGainFramework.isBoundedInfinitesimalFlex_imagPartVec
    (fun e ↦ 𝒢.base.φ (o.quotientGain_adj e)) (fun _ ↦ rfl) 𝒢.τ rfl hu

/-- Transport a uniformly bounded real velocity field $u : V \to X$ to
$\ell^\infty(\Gamma, X_{\mathbb{C}}^{V_0})$ via $f(\gamma)_{v_0} = u(\gamma \tilde{v}_0)$. -/
def QuotientOrientation.liftRealField (o : QuotientOrientation 𝒢) [Fintype (VertexOrbit 𝒢)]
    (u : V → X) (hu : ∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C) :
    Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X) :=
  let C := max (Classical.choose hu) 0
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun γ ↦ WithLp.toLp 2 fun v₀ ↦
      WithLp.toLp 2 (Complexification.ofReal (u (o.coveringGraphEquiv (v₀, γ)))))
    (Real.sqrt (Fintype.card (VertexOrbit 𝒢) : ℝ) * C)
    (fun γ ↦ by
      have hsq : ‖WithLp.toLp 2 (fun v₀ : VertexOrbit 𝒢 ↦
          WithLp.toLp 2 (Complexification.ofReal (u (o.coveringGraphEquiv (v₀, γ)))))‖ ^ 2 ≤
          (Real.sqrt (Fintype.card (VertexOrbit 𝒢) : ℝ) * C) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ∑ v₀ : VertexOrbit 𝒢,
              ‖WithLp.toLp 2 (Complexification.ofReal (u (o.coveringGraphEquiv (v₀, γ))))‖ ^ 2
            ≤ ∑ _v₀ : VertexOrbit 𝒢, C ^ 2 := by
              refine Finset.sum_le_sum fun v₀ _ ↦ ?_
              rw [WithLp.complexification_norm_toLp_ofReal]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((Classical.choose_spec hu _).trans (le_max_left _ 0)) 2
          _ = (Fintype.card (VertexOrbit 𝒢) : ℝ) * C ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ 0)))

@[simp, grind =]
theorem QuotientOrientation.liftRealField_apply (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] (u : V → X) (hu : ∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C)
    (γ : Γ) (v₀ : VertexOrbit 𝒢) :
    o.liftRealField u hu γ v₀ =
      WithLp.toLp 2 (Complexification.ofReal (u (𝒢.θ (Multiplicative.ofAdd γ) (o.rep v₀)))) := by
  rfl

/-- Explicit action of the quotient gain framework operator on a lifted real velocity field. -/
theorem QuotientOrientation.gainFrameworkOp_liftRealField_apply (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)]
    (u : V → X) (hu : ∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C) (γ : Γ) (e : EdgeOrbit 𝒢)
    (hadj : G.Adj (o.coveringGraphEquiv (o.quotientGraph.src e, γ))
      (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ + o.quotientGain e))) :
    o.toGainFramework.gainFrameworkOp (o.liftRealField u hu) γ e =
      WithLp.toLp 2 (Complexification.ofReal
        (𝒢.base.φ hadj (u (o.coveringGraphEquiv (o.quotientGraph.src e, γ)) -
          u (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ + o.quotientGain e))))) := by
  rw [GainFramework.gainFrameworkOp_apply, o.toGainFramework_φ, o.toGainFramework_τ,
    o.toGainFramework_m, o.toGainFramework_G₀, o.liftRealField_apply, o.liftRealField_apply,
    o.base_φ_eq_of_covering e γ hadj]
  apply WithLp.ofLp_injective 2
  ext
  · simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, Complexification.ofReal_re,
      dτ_complexifyTau_re, WithLp.ofLp_sub, Complexification.sub_re,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe,
      QuotientOrientation.coveringGraphEquiv_apply]
  · simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_im, Complexification.ofReal_im,
      dτ_complexifyTau_im, WithLp.ofLp_sub, Complexification.sub_im, sub_self, map_zero]

/-- Covering-flex correspondence: a uniformly bounded real velocity field $u : V \to X$ is an
infinitesimal flex of $\mathcal{G}$ iff its lift to $\ell^\infty(\Gamma, X_{\mathbb{C}}^{V_0})$ is
a bounded infinitesimal flex of the quotient gain framework $\mathcal{G}_0$. -/
theorem QuotientOrientation.isBoundedInfinitesimalFlex_liftRealField_iff
    (o : QuotientOrientation 𝒢) [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)]
    (u : V → X) (hu : ∃ C : ℝ, ∀ v : V, ‖u v‖ ≤ C) :
    o.toGainFramework.IsBoundedInfinitesimalFlex (o.liftRealField u hu) ↔
      IsRealInfinitesimalFlex 𝒢.base u := by
  constructor
  · intro hflex v w hadj
    obtain ⟨⟨u₁, γ₁⟩, rfl⟩ := o.coveringGraphEquiv.surjective v
    obtain ⟨⟨u₂, γ₂⟩, rfl⟩ := o.coveringGraphEquiv.surjective w
    rcases o.coveringGraphEquiv.map_rel_iff.mp hadj with ⟨e, hse, hte, hm⟩ | ⟨e, hse, hte, hm⟩
    · subst hse; subst hte; subst hm
      have h0 : o.toGainFramework.gainFrameworkOp (o.liftRealField u hu) γ₁ e = 0 := by
        rw [o.toGainFramework.isBoundedInfinitesimalFlex_iff.mp hflex]; rfl
      rw [o.gainFrameworkOp_liftRealField_apply u hu γ₁ e hadj] at h0
      simpa using congrArg (fun z : ComplexifiedHilbert Y ↦ z.ofLp.re) h0
    · subst hse; subst hte; subst hm
      have h0 : o.toGainFramework.gainFrameworkOp (o.liftRealField u hu) γ₂ e = 0 := by
        rw [o.toGainFramework.isBoundedInfinitesimalFlex_iff.mp hflex]; rfl
      rw [o.gainFrameworkOp_liftRealField_apply u hu γ₂ e hadj.symm] at h0
      have hrev : 𝒢.base.φ hadj.symm
          (u (o.coveringGraphEquiv (o.quotientGraph.src e, γ₂)) -
            u (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ₂ + o.quotientGain e))) = 0 := by
        simpa using congrArg (fun z : ComplexifiedHilbert Y ↦ z.ofLp.re) h0
      rw [𝒢.base.φ_symm_apply, neg_eq_zero,
        show u (o.coveringGraphEquiv (o.quotientGraph.src e, γ₂)) -
            u (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ₂ + o.quotientGain e)) =
          -(u (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ₂ + o.quotientGain e)) -
            u (o.coveringGraphEquiv (o.quotientGraph.src e, γ₂))) by abel,
        map_neg, neg_eq_zero] at hrev
      exact hrev
  · intro hflex
    rw [GainFramework.isBoundedInfinitesimalFlex_iff]
    ext γ e
    have hadj : G.Adj (o.coveringGraphEquiv (o.quotientGraph.src e, γ))
        (o.coveringGraphEquiv (o.quotientGraph.tgt e, γ + o.quotientGain e)) :=
      o.coveringGraphEquiv.map_rel_iff.mpr (Or.inl ⟨e, rfl, rfl, rfl⟩)
    rw [o.gainFrameworkOp_liftRealField_apply u hu γ e hadj, hflex hadj]
    simp

/-- Real-linear isomorphism between bounded real infinitesimal flexes of a $\Gamma$-symmetric
framework $\mathcal{G}$ and real-part bounded infinitesimal flexes of its quotient gain framework
$\mathcal{G}_0$. -/
def QuotientOrientation.boundedRealFlexEquiv (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)] :
    boundedRealInfinitesimalFlexSubmodule 𝒢.base ≃ₗ[ℝ]
      realBoundedInfinitesimalFlexSubmodule o.toGainFramework where
  toFun u :=
    ⟨o.liftRealField u.1 u.2.1,
      (o.isBoundedInfinitesimalFlex_liftRealField_iff u.1 u.2.1).mpr u.2.2,
      fun _ _ ↦ by simp⟩
  invFun f :=
    ⟨o.lowerRealField f.1,
      o.lowerRealField_bounded f.1,
      (o.isBoundedInfinitesimalFlex_liftRealField_iff
        (o.lowerRealField f.1) (o.lowerRealField_bounded f.1)).mp (by
          have heq : o.liftRealField (o.lowerRealField f.1)
              (o.lowerRealField_bounded f.1) = f.1 := by
            ext γ v₀; apply WithLp.ofLp_injective 2; ext
            · simp
            · simp [f.2.2 γ v₀]
          rw [heq]; exact f.2.1)⟩
  map_add' _ _ := by ext γ v₀; apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' _ _ := by ext γ v₀; apply WithLp.ofLp_injective 2; ext <;> simp
  left_inv u := by
    ext v; obtain ⟨⟨v₀, γ⟩, rfl⟩ := o.coveringGraphEquiv.surjective v
    simp
  right_inv f := by
    ext γ v₀; apply WithLp.ofLp_injective 2; ext
    · simp
    · simp [f.2.2 γ v₀]

@[simp, grind =]
theorem QuotientOrientation.boundedRealFlexEquiv_apply (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)]
    (u : boundedRealInfinitesimalFlexSubmodule 𝒢.base) (γ : Γ) (v₀ : VertexOrbit 𝒢) :
    (o.boundedRealFlexEquiv u : Γ →ᵇ PiLp 2 (fun _ : VertexOrbit 𝒢 ↦ ComplexifiedHilbert X)) γ v₀ =
      WithLp.toLp 2 (Complexification.ofReal (u.1 (𝒢.θ (Multiplicative.ofAdd γ) (o.rep v₀)))) := by
  rfl

@[simp, grind =]
theorem QuotientOrientation.boundedRealFlexEquiv_symm_apply (o : QuotientOrientation 𝒢)
    [Fintype (VertexOrbit 𝒢)] [Fintype (EdgeOrbit 𝒢)]
    (f : realBoundedInfinitesimalFlexSubmodule o.toGainFramework) (v : V) :
    ((o.boundedRealFlexEquiv.symm f : boundedRealInfinitesimalFlexSubmodule 𝒢.base) : V → X) v =
      o.lowerRealField f.1 v := by rfl

end CoveringFlexEquiv

end RealImagAndCoveringFlex

end Papers.arxiv_2503_22457
