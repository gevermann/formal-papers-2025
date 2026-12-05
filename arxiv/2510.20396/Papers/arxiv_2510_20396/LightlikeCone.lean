module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Handan Oztekin, "A review on
   the Vn-slant helices in lightlike cone Qn+1 En+2", arXiv:2510.20396,
   https://arxiv.org/abs/2510.20396. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20396.Defs

/-!
# Pseudo-Euclidean Space, Lightlike Cone, and Asymptotic Orthonormal Frames

This module formalizes the ambient semi-Riemannian geometry of Section 2 of Almaz and Öztekin
(`arXiv:2510.20396v1`), building on `Papers.arxiv_2510_20396.Defs` and
`PaperLib.Geometry.PseudoRiemannian.LightlikeCone` (`PseudoEuclidean.*`): pseudo-Euclidean space
$E_q^m$ of signature $(m - q, q)$, Lorentzian $(n + 2)$-space $E_1^{n+2}$, causal character of
vectors and subspaces, the pseudo-Riemannian null cone $\mathbb{Q}_q^n(c, r)$ and lightlike cone
$\mathbb{Q}^{n+1} \subset E_1^{n+2}$, null-orthogonality, asymptotic orthonormal and
pseudo-orthonormal frames, and frame expansions.

## Main declarations

* `pseudoEuclideanBilin_apply`, `pseudoEuclideanBilin_symm`, `pseudoEuclideanQuad_apply`,
  `pseudoEuclideanQuad_eq_bilin`: coordinate and symmetry identities for $E_q^m$ (eq. (2.1)).
* `lorentzInner_apply`, `lorentzNormSq_apply`, `lorentzInner_symm`, and linearity lemmas:
  Lorentzian inner product and quadratic norm on $E_1^{n+2}$.
* `mem_lightlikeCone_iff`, `lightlikeCone_eq_pseudoNullCone`: lightlike cone
  $\mathbb{Q}^{n+1} \subset E_1^{n+2}$.
* `IsSpacelike.not_isTimelike`, `IsSpacelike.not_isNull`, `IsTimelike.not_isNull`,
  `isSpacelike_or_isTimelike_or_isNull_of_ne_zero`, `exists_causal_vector_witnesses`: causal
  character trichotomy and mutual exclusion for nonzero vectors in $E_1^{n+2}$.
* `isSpacelikeSubspace_or_isTimelikeSubspace_or_isDegenerateSubspace`,
  `exists_causal_subspace_separation`, `isDegenerateSubspace_ortho_null`,
  `lorentzInner_self_nonneg_of_ortho_null`, `lorentzInner_self_eq_zero_iff_of_ortho_null`,
  `isSpacelike_of_ortho_null_not_smul`: causal subspace trichotomy and null-orthogonality.
* `stdPseudoOrthoFrame`, `stdAsymptoticOrthoFrame`, `pseudoOrtho_toAsymptotic_toPseudo`,
  `asymptoticOrtho_toPseudo_toAsymptotic`, `asymptoticFrame_decomp`, `asymptoticFrame_inner_eq`,
  `asymptoticFrame_normSq_eq`, `asymptoticFrame_mem_spacelikeNormalSubspace_iff`,
  `asymptoticFrame_isSpacelikeSubspace_normal`, `asymptoticFrame_sup_normal_eq_top`,
  `existsUnique_transversalNull`, `exists_asymptoticOrthoFrame`: asymptotic and pseudo-orthonormal
  frames and coordinate expansions (eq. (2.3)).

## Source correspondence

* Section 2, eq. (2.1), null cone $\mathbb{Q}_q^n(c, r)$ and lightlike cone $\mathbb{Q}^{n+1}$,
  causal character, asymptotic orthonormal frame, and pseudo-orthonormal frame
  (`Vn_slant_helices_Curves_in_Lightlike_Cone_n-Space.tex`).

## Formalization notes

* The auxiliary radius parameter $r > 0$ in $\mathbb{Q}_q^n(c, r)$ does not
  enter the defining nullity equation $d(x - c, x - c) = 0$ and is omitted in `pseudoNullCone`.
-/

public section

namespace Papers.arxiv_2510_20396

/-! ### 1. Pseudo-Euclidean Bilinear and Quadratic Forms -/

theorem pseudoEuclideanBilin_apply (m q : ℕ) (x y : Fin m → ℝ) :
    pseudoEuclideanBilin m q x y =
      ∑ i : Fin m, (if (i : ℕ) < m - q then (1 : ℝ) else -1) * x i * y i :=
  PseudoEuclidean.pseudoEuclideanBilin_apply m q x y

theorem pseudoEuclideanBilin_symm (m q : ℕ) (x y : Fin m → ℝ) :
    pseudoEuclideanBilin m q x y = pseudoEuclideanBilin m q y x :=
  (PseudoEuclidean.isSymm_pseudoEuclideanBilin m q).eq x y

theorem pseudoEuclideanQuad_apply (m q : ℕ) (x : Fin m → ℝ) :
    pseudoEuclideanQuad m q x =
      ∑ i : Fin m, (if (i : ℕ) < m - q then (1 : ℝ) else -1) * x i * x i :=
  PseudoEuclidean.pseudoEuclideanQuad_apply m q x

theorem pseudoEuclideanQuad_eq_bilin (m q : ℕ) (x : Fin m → ℝ) :
    pseudoEuclideanQuad m q x = pseudoEuclideanBilin m q x x :=
  (PseudoEuclidean.pseudoEuclideanQuad_eq_inner m q x).trans
    (PseudoEuclidean.pseudoEuclideanInner_eq_bilin m q x x)

/-! ### 2. Lorentzian Inner Product and Quadratic Norm on $E_1^{n+2}$ -/

theorem lorentzInner_eq_sum (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n x y = ∑ i : Fin (n + 2), PseudoEuclidean.lorentzSign n i * x i * y i :=
  PseudoEuclidean.lorentzInner_eq_sum n x y

theorem lorentzNormSq_def (n : ℕ) (x : Fin (n + 2) → ℝ) :
    lorentzNormSq n x = lorentzInner n x x :=
  rfl

theorem lorentzInner_apply (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n x y =
      (∑ i : Fin (n + 1), x i.castSucc * y i.castSucc) -
        x (Fin.last (n + 1)) * y (Fin.last (n + 1)) :=
  PseudoEuclidean.lorentzInner_apply n x y

theorem lorentzNormSq_apply (n : ℕ) (x : Fin (n + 2) → ℝ) :
    lorentzNormSq n x =
      (∑ i : Fin (n + 1), x i.castSucc ^ 2) - x (Fin.last (n + 1)) ^ 2 := by
  simp [lorentzNormSq_def, lorentzInner_apply, sq]

theorem lorentzInner_symm (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n x y = lorentzInner n y x :=
  PseudoEuclidean.lorentzInner_comm n x y

theorem lorentzInner_zero_left (n : ℕ) (y : Fin (n + 2) → ℝ) :
    lorentzInner n 0 y = 0 :=
  PseudoEuclidean.lorentzInner_zero_left n y

theorem lorentzInner_zero_right (n : ℕ) (x : Fin (n + 2) → ℝ) :
    lorentzInner n x 0 = 0 :=
  PseudoEuclidean.lorentzInner_zero_right n x

theorem lorentzInner_add_left (n : ℕ) (x₁ x₂ y : Fin (n + 2) → ℝ) :
    lorentzInner n (x₁ + x₂) y = lorentzInner n x₁ y + lorentzInner n x₂ y :=
  PseudoEuclidean.lorentzInner_add_left n x₁ x₂ y

theorem lorentzInner_add_right (n : ℕ) (x y₁ y₂ : Fin (n + 2) → ℝ) :
    lorentzInner n x (y₁ + y₂) = lorentzInner n x y₁ + lorentzInner n x y₂ :=
  PseudoEuclidean.lorentzInner_add_right n x y₁ y₂

theorem lorentzInner_sub_left (n : ℕ) (x₁ x₂ y : Fin (n + 2) → ℝ) :
    lorentzInner n (x₁ - x₂) y = lorentzInner n x₁ y - lorentzInner n x₂ y :=
  PseudoEuclidean.lorentzInner_sub_left n x₁ x₂ y

theorem lorentzInner_sub_right (n : ℕ) (x y₁ y₂ : Fin (n + 2) → ℝ) :
    lorentzInner n x (y₁ - y₂) = lorentzInner n x y₁ - lorentzInner n x y₂ :=
  PseudoEuclidean.lorentzInner_sub_right n x y₁ y₂

theorem lorentzInner_smul_left (n : ℕ) (c : ℝ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n (c • x) y = c * lorentzInner n x y :=
  PseudoEuclidean.lorentzInner_smul_left n c x y

theorem lorentzInner_smul_right (n : ℕ) (c : ℝ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n x (c • y) = c * lorentzInner n x y :=
  PseudoEuclidean.lorentzInner_smul_right n c x y

theorem lorentzInner_neg_left (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n (-x) y = -lorentzInner n x y :=
  PseudoEuclidean.lorentzInner_neg_left n x y

theorem lorentzInner_neg_right (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    lorentzInner n x (-y) = -lorentzInner n x y :=
  PseudoEuclidean.lorentzInner_neg_right n x y

theorem lorentzInner_sum_left {ι : Type*} (n : ℕ) (s : Finset ι)
    (f : ι → Fin (n + 2) → ℝ) (y : Fin (n + 2) → ℝ) :
    lorentzInner n (∑ i ∈ s, f i) y = ∑ i ∈ s, lorentzInner n (f i) y :=
  PseudoEuclidean.lorentzInner_sum_left s f y

theorem lorentzInner_sum_right {ι : Type*} (n : ℕ) (s : Finset ι)
    (x : Fin (n + 2) → ℝ) (f : ι → Fin (n + 2) → ℝ) :
    lorentzInner n x (∑ i ∈ s, f i) = ∑ i ∈ s, lorentzInner n x (f i) :=
  PseudoEuclidean.lorentzInner_sum_right x s f

/-! ### 3. Lightlike Cone $\mathbb{Q}^{n+1}$ -/

theorem mem_lightlikeCone_iff (n : ℕ) (x : Fin (n + 2) → ℝ) :
    x ∈ lightlikeCone n ↔ lorentzNormSq n x = 0 :=
  PseudoEuclidean.mem_lightlikeCone_iff

theorem lightlikeCone_eq_pseudoNullCone (n : ℕ) :
    lightlikeCone n = pseudoNullCone (n + 1) 1 0 :=
  rfl

/-! ### 4. Causal Character of Vectors in $E_1^{n+2}$ -/

theorem IsSpacelike.not_isTimelike {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : IsSpacelike n v) :
    ¬ IsTimelike n v := by
  rw [isSpacelike_def, isTimelike_def] at *
  exact hv.not_isTimelikeVec

theorem IsSpacelike.not_isNull {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : IsSpacelike n v) :
    ¬ IsNull n v := by
  rw [isSpacelike_def, isNull_def] at *
  exact fun h ↦ hv.not_isNullVec h.2

theorem IsTimelike.not_isNull {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : IsTimelike n v) :
    ¬ IsNull n v := by
  rw [isTimelike_def, isNull_def] at *
  exact fun h ↦ hv.not_isNullVec h.2

theorem isSpacelike_or_isTimelike_or_isNull_of_ne_zero {n : ℕ} {v : Fin (n + 2) → ℝ}
    (hv : v ≠ 0) : IsSpacelike n v ∨ IsTimelike n v ∨ IsNull n v := by
  rw [isSpacelike_def, isTimelike_def, isNull_def]
  rcases TauCeti.Manifold.isSpacelikeVec_or_isTimelikeVec_or_isNullVec
    (PseudoEuclidean.lorentzBilin n) v with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hv, h⟩)

theorem ne_zero_of_isSpacelike {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : IsSpacelike n v) : v ≠ 0 :=
  PseudoEuclidean.ne_zero_of_isSpacelikeVec_lorentzBilin ((isSpacelike_def n v).mp hv)

theorem ne_zero_of_isTimelike {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : IsTimelike n v) : v ≠ 0 :=
  PseudoEuclidean.ne_zero_of_isTimelikeVec_lorentzBilin ((isTimelike_def n v).mp hv)

theorem ne_zero_of_isNull {n : ℕ} {v : Fin (n + 2) → ℝ} (hv : IsNull n v) : v ≠ 0 :=
  ((isNull_def n v).mp hv).1

theorem exists_causal_vector_witnesses (n : ℕ) :
    (∃ v : Fin (n + 2) → ℝ, IsSpacelike n v ∧ ¬ IsTimelike n v ∧ ¬ IsNull n v) ∧
    (∃ v : Fin (n + 2) → ℝ, IsTimelike n v ∧ ¬ IsSpacelike n v ∧ ¬ IsNull n v) ∧
    (∃ v : Fin (n + 2) → ℝ, IsNull n v ∧ ¬ IsSpacelike n v ∧ ¬ IsTimelike n v) := by
  let Fp := PseudoEuclidean.stdPseudoOrthoFrame n
  let Fa := PseudoEuclidean.stdAsymptoticOrthoFrame n
  have hsp : IsSpacelike n Fp.eSpace := (isSpacelike_iff n Fp.eSpace).mpr (by
    have h := Fp.eSpace_norm
    change lorentzInner n Fp.eSpace Fp.eSpace = 1 at h
    linarith)
  have htm : IsTimelike n Fp.eTime := (isTimelike_iff n Fp.eTime).mpr (by
    have h := Fp.eTime_norm
    change lorentzInner n Fp.eTime Fp.eTime = -1 at h
    linarith)
  have hnl : IsNull n Fa.x := (isNull_iff n Fa.x).mpr ⟨fun h0 ↦ by
    have hxy := Fa.x_inner_y
    rw [h0, PseudoEuclidean.lorentzInner_zero_left] at hxy
    norm_num at hxy, Fa.x_null⟩
  exact ⟨⟨Fp.eSpace, hsp, hsp.not_isTimelike, hsp.not_isNull⟩,
    ⟨Fp.eTime, htm, fun h ↦ h.not_isTimelike htm, htm.not_isNull⟩,
    ⟨Fa.x, hnl, fun h ↦ h.not_isNull hnl, fun h ↦ h.not_isNull hnl⟩⟩

/-! ### 5. Causal Subspaces and Lorentzian Null-Orthogonality -/

theorem isSpacelikeSubspace_nondegenerate_restrict
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {S : Submodule ℝ V}
    (hs : IsSpacelikeSubspace B S) (hB : B.IsSymm) :
    (B.restrict S).Nondegenerate :=
  PseudoEuclidean.IsSpacelikeSubspace.nondegenerate_restrict hs hB

theorem isSpacelikeSubspace_not_isDegenerateSubspace
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {S : Submodule ℝ V}
    (hs : IsSpacelikeSubspace B S) (hB : B.IsSymm) :
    ¬ IsDegenerateSubspace B S :=
  PseudoEuclidean.IsSpacelikeSubspace.not_isDegenerateSubspace hs hB

theorem isSpacelikeSubspace_not_isTimelikeSubspace
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {S : Submodule ℝ V}
    (hs : IsSpacelikeSubspace B S) :
    ¬ IsTimelikeSubspace B S :=
  PseudoEuclidean.IsSpacelikeSubspace.not_isTimelikeSubspace hs

theorem isTimelikeSubspace_not_isDegenerateSubspace
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {S : Submodule ℝ V}
    (ht : IsTimelikeSubspace B S) :
    ¬ IsDegenerateSubspace B S :=
  PseudoEuclidean.IsTimelikeSubspace.not_isDegenerateSubspace ht

theorem isSpacelikeSubspace_or_isTimelikeSubspace_or_isDegenerateSubspace
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (S : Submodule ℝ V) :
    IsSpacelikeSubspace B S ∨ IsTimelikeSubspace B S ∨ IsDegenerateSubspace B S :=
  PseudoEuclidean.isSpacelikeSubspace_or_isTimelikeSubspace_or_isDegenerateSubspace B hB S

theorem exists_causal_subspace_separation :
    (∃ S : Submodule ℝ (Fin 2 → ℝ), IsSpacelikeSubspace (lorentzBilin 0) S ∧
      ¬ IsTimelikeSubspace (lorentzBilin 0) S ∧ ¬ IsDegenerateSubspace (lorentzBilin 0) S) ∧
    (∃ S : Submodule ℝ (Fin 2 → ℝ), IsTimelikeSubspace (lorentzBilin 0) S ∧
      ¬ IsSpacelikeSubspace (lorentzBilin 0) S ∧ ¬ IsDegenerateSubspace (lorentzBilin 0) S) ∧
    (∃ S : Submodule ℝ (Fin 2 → ℝ), IsDegenerateSubspace (lorentzBilin 0) S ∧
      ¬ IsSpacelikeSubspace (lorentzBilin 0) S ∧ ¬ IsTimelikeSubspace (lorentzBilin 0) S) :=
  PseudoEuclidean.exists_causal_subspace_separation

theorem isDegenerateSubspace_ortho_null {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) :
    IsDegenerateSubspace (lorentzBilin n) (LinearMap.ker (lorentzBilin n x)) :=
  PseudoEuclidean.isDegenerateSubspace_ortho_null hx hx0

theorem lorentzInner_self_nonneg_of_ortho_null {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0) :
    0 ≤ lorentzInner n w w :=
  PseudoEuclidean.lorentzInner_self_nonneg_of_ortho_null hx hx0 hxw

theorem lorentzInner_self_eq_zero_iff_of_ortho_null {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0) :
    lorentzInner n w w = 0 ↔ ∃ c : ℝ, w = c • x :=
  PseudoEuclidean.lorentzInner_self_eq_zero_iff_of_ortho_null hx hx0 hxw

theorem isSpacelike_of_ortho_null_not_smul {n : ℕ} {x w : Fin (n + 2) → ℝ}
    (hx : x ∈ lightlikeCone n) (hx0 : x ≠ 0) (hxw : lorentzInner n x w = 0)
    (hne : ∀ c : ℝ, w ≠ c • x) : IsSpacelike n w :=
  (isSpacelike_def n w).mpr
    (PseudoEuclidean.isSpacelikeVec_of_ortho_null_not_smul hx hx0 hxw hne)

/-! ### 6. Asymptotic Orthonormal and Pseudo-Orthonormal Frames -/

/-- Standard coordinate pseudo-orthonormal frame on $E_1^{n+2}$. -/
abbrev stdPseudoOrthoFrame := PseudoEuclidean.stdPseudoOrthoFrame

/-- Standard coordinate asymptotic orthonormal frame on $E_1^{n+2}$. -/
noncomputable abbrev stdAsymptoticOrthoFrame := PseudoEuclidean.stdAsymptoticOrthoFrame

theorem pseudoOrtho_toAsymptotic_toPseudo {n : ℕ} (F : PseudoOrthoFrame n) :
    F.toAsymptotic.toPseudo = F :=
  PseudoEuclidean.PseudoOrthoFrame.toAsymptotic_toPseudo F

theorem asymptoticOrtho_toPseudo_toAsymptotic {n : ℕ} (F : AsymptoticOrthoFrame n) :
    F.toPseudo.toAsymptotic = F :=
  PseudoEuclidean.AsymptoticOrthoFrame.toPseudo_toAsymptotic F

theorem asymptoticFrame_decomp {n : ℕ} (F : AsymptoticOrthoFrame n) (W : Fin (n + 2) → ℝ) :
    W = lorentzInner n W F.y • F.x + lorentzInner n W F.x • F.y +
      ∑ i : Fin n, lorentzInner n W (F.V i) • F.V i :=
  F.decomp W

theorem asymptoticFrame_inner_eq {n : ℕ} (F : AsymptoticOrthoFrame n)
    (W Z : Fin (n + 2) → ℝ) :
    lorentzInner n W Z =
      lorentzInner n W F.y * lorentzInner n Z F.x +
        lorentzInner n W F.x * lorentzInner n Z F.y +
        ∑ i : Fin n, lorentzInner n W (F.V i) * lorentzInner n Z (F.V i) :=
  F.inner_eq W Z

theorem asymptoticFrame_normSq_eq {n : ℕ} (F : AsymptoticOrthoFrame n) (W : Fin (n + 2) → ℝ) :
    lorentzNormSq n W =
      2 * lorentzInner n W F.x * lorentzInner n W F.y +
        ∑ i : Fin n, lorentzInner n W (F.V i) ^ 2 :=
  F.normSq_eq W

theorem asymptoticFrame_mem_spacelikeNormalSubspace_iff
    {n : ℕ} (F : AsymptoticOrthoFrame n) (hn : 1 ≤ n) (w : Fin (n + 2) → ℝ) :
    w ∈ F.spacelikeNormalSubspace hn ↔
      lorentzInner n w F.x = 0 ∧ lorentzInner n w F.y = 0 ∧
        lorentzInner n w (F.V ⟨0, hn⟩) = 0 :=
  F.mem_spacelikeNormalSubspace_iff_ortho hn w

theorem asymptoticFrame_isSpacelikeSubspace_normal
    {n : ℕ} (F : AsymptoticOrthoFrame n) (hn : 1 ≤ n) :
    IsSpacelikeSubspace (lorentzBilin n) (F.spacelikeNormalSubspace hn) :=
  F.isSpacelikeSubspace_spacelikeNormalSubspace hn

theorem asymptoticFrame_sup_normal_eq_top
    {n : ℕ} (F : AsymptoticOrthoFrame n) (hn : 1 ≤ n) :
    Submodule.span ℝ {F.x, F.y, F.V ⟨0, hn⟩} ⊔ F.spacelikeNormalSubspace hn = ⊤ :=
  F.sup_spacelikeNormalSubspace_eq_top hn

theorem existsUnique_transversalNull {n : ℕ} {x : Fin (n + 2) → ℝ} (hx : x ∈ lightlikeCone n)
    (hx0 : x ≠ 0) (V : Fin n → Fin (n + 2) → ℝ) (hxV : ∀ i : Fin n, lorentzInner n x (V i) = 0)
    (hVV : ∀ i j : Fin n, lorentzInner n (V i) (V j) = if i = j then 1 else 0) :
    ∃! y : Fin (n + 2) → ℝ, lorentzInner n y y = 0 ∧ lorentzInner n x y = 1 ∧
      ∀ i : Fin n, lorentzInner n y (V i) = 0 :=
  PseudoEuclidean.existsUnique_transversalNull hx hx0 V hxV hVV

theorem exists_asymptoticOrthoFrame (n : ℕ) :
    ∃ F : AsymptoticOrthoFrame n, F.x ≠ 0 ∧ F.y ≠ 0 ∧ F.x ≠ F.y :=
  PseudoEuclidean.exists_asymptoticOrthoFrame n

end Papers.arxiv_2510_20396
