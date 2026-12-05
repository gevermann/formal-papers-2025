module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.ModelHomotopy
public import Papers.arxiv_2503_03948.PerturbationAndFlattening

/-!
# Complete Physical Homotopy Classification in $\mathcal{M}_0(\mathcal{R}, 2m)$ (Section SI.E)

This module transfers the homotopy classification of $\mathcal{M}_0(\mathcal{K}, 2m)$ back to the
physical $C_2\mathcal{T}$-symmetric model space $\mathcal{M}_0(\mathcal{R}, 2m)$ via the unitary
basis change $W = \frac{1}{\sqrt{2}}(C_2 + iI)$ (`modelTripleEquiv`) from Supplementary Section SI.E
of Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix
Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Section SI.E: `ArePathConnectedInModelR`, `arePathConnectedInModelR_refl`,
  `arePathConnectedInModelR_symm`, `arePathConnectedInModelR_trans`,
  `arePathConnectedInModelR_iff_modelTripleEquiv`, `canonicalModelRPos`, `canonicalModelRNeg`,
  `fragileIndex_eq_pfaffianK_sign`, `fragileIndex_canonicalModelRPos`,
  `fragileIndex_canonicalModelRNeg`, `exists_path_to_canonicalModelR`,
  `arePathConnectedInModelR_zero_iff`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### Physical classification in $\mathcal{M}_0(\mathcal{R}, 2m)$ (Section SI.E) -/

/-- Two triples `T₁ T₂ : ModelTripleR C₂ ε` are path-connected in
$\mathcal{M}_\epsilon(\mathcal{R}, 2m)$ if there is a continuous path of triples in
$\mathcal{M}_\epsilon(\mathcal{R}, 2m)$ on $[0, 1]$ joining `T₁` at `t = 0` to `T₂` at `t = 1`.
-/
def ArePathConnectedInModelR {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    (T₁ T₂ : ModelTripleR C₂ ε) : Prop :=
  ∃ (X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
    (∀ i j, Continuous fun t ↦ X t i j) ∧
    (∀ i j, Continuous fun t ↦ Y t i j) ∧
    (∀ i j, Continuous fun t ↦ H t i j) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) ∧
      Commute (X t) (Y t) ∧
      ‖H t * X t - X t * H t‖ ≤ ε ∧
      ‖H t * Y t - Y t * H t‖ ≤ ε ∧
      IsUnit (spectralLocalizerOrigin (X t) (Y t) (H t))) ∧
    X 0 = T₁.X ∧ Y 0 = T₁.Y ∧ H 0 = T₁.H ∧
    X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H

/-- Definitional unfolding of `ArePathConnectedInModelR`. -/
theorem arePathConnectedInModelR_def {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    (T₁ T₂ : ModelTripleR C₂ ε) :
    ArePathConnectedInModelR T₁ T₂ =
      ∃ (X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        (∀ i j, Continuous fun t ↦ X t i j) ∧
        (∀ i j, Continuous fun t ↦ Y t i j) ∧
        (∀ i j, Continuous fun t ↦ H t i j) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) ∧
          Commute (X t) (Y t) ∧
          ‖H t * X t - X t * H t‖ ≤ ε ∧
          ‖H t * Y t - Y t * H t‖ ≤ ε ∧
          IsUnit (spectralLocalizerOrigin (X t) (Y t) (H t))) ∧
        X 0 = T₁.X ∧ Y 0 = T₁.Y ∧ H 0 = T₁.H ∧
        X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H := by
  unfold ArePathConnectedInModelR
  rfl

/-- Characterization of `ArePathConnectedInModelR`. -/
theorem arePathConnectedInModelR_iff {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    (T₁ T₂ : ModelTripleR C₂ ε) :
    ArePathConnectedInModelR T₁ T₂ ↔
      ∃ (X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        (∀ i j, Continuous fun t ↦ X t i j) ∧
        (∀ i j, Continuous fun t ↦ Y t i j) ∧
        (∀ i j, Continuous fun t ↦ H t i j) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsC2TSymmetricTriple C₂ (X t) (Y t) (H t) ∧
          Commute (X t) (Y t) ∧
          ‖H t * X t - X t * H t‖ ≤ ε ∧
          ‖H t * Y t - Y t * H t‖ ≤ ε ∧
          IsUnit (spectralLocalizerOrigin (X t) (Y t) (H t))) ∧
        X 0 = T₁.X ∧ Y 0 = T₁.Y ∧ H 0 = T₁.H ∧
        X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H := by
  unfold ArePathConnectedInModelR
  rfl

/-- Extensionality lemma for `ModelTripleR C₂ ε`. -/
theorem modelTripleR_ext {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    {T₁ T₂ : ModelTripleR C₂ ε}
    (hX : T₁.X = T₂.X) (hY : T₁.Y = T₂.Y) (hH : T₁.H = T₂.H) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [ModelTripleR.mk.injEq]
  exact ⟨hX, hY, hH⟩

/-- Reflexivity of path-connectedness in $\mathcal{M}_\epsilon(\mathcal{R}, 2m)$. -/
theorem arePathConnectedInModelR_refl {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    (T : ModelTripleR C₂ ε) : ArePathConnectedInModelR T T := by
  rw [arePathConnectedInModelR_iff]
  exact ⟨fun _ ↦ T.X, fun _ ↦ T.Y, fun _ ↦ T.H,
    fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const,
    fun _ _ ↦ ⟨T.symm, T.comm_X_Y, T.comm_H_X, T.comm_H_Y, T.invertible⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Symmetry of path-connectedness in $\mathcal{M}_\epsilon(\mathcal{R}, 2m)$. -/
theorem arePathConnectedInModelR_symm {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    {T₁ T₂ : ModelTripleR C₂ ε} (h : ArePathConnectedInModelR T₁ T₂) :
    ArePathConnectedInModelR T₂ T₁ := by
  rw [arePathConnectedInModelR_iff] at h ⊢
  obtain ⟨X, Y, H, hXc, hYc, hHc, hM, hX0, hY0, hH0, hX1, hY1, hH1⟩ := h
  refine ⟨fun t ↦ X (1 - t), fun t ↦ Y (1 - t), fun t ↦ H (1 - t),
    fun i j ↦ (hXc i j).comp (continuous_const.sub continuous_id),
    fun i j ↦ (hYc i j).comp (continuous_const.sub continuous_id),
    fun i j ↦ (hHc i j).comp (continuous_const.sub continuous_id),
    fun t ht ↦ hM (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hX1
  · simpa using hY1
  · simpa using hH1
  · simpa using hX0
  · simpa using hY0
  · simpa using hH0

/-- Entrywise continuity of the concatenated matrix path `gluePath f g` when `f 1 = g 0`. -/
theorem continuous_gluePath_matrix {α β : Type*}
    {f g : ℝ → Matrix α β ℂ}
    (hf : ∀ i j, Continuous fun t ↦ f t i j)
    (hg : ∀ i j, Continuous fun t ↦ g t i j)
    (hfg : f 1 = g 0) (i : α) (j : β) :
    Continuous fun t ↦ gluePath f g t i j := by
  have heq : (fun t ↦ gluePath f g t i j) =
      gluePath (fun t ↦ f t i j) (fun t ↦ g t i j) := by
    ext t
    by_cases h : t ≤ 1 / 2
    · rw [gluePath_of_le _ _ h, gluePath_of_le _ _ h]
    · rw [gluePath_of_not_le _ _ h, gluePath_of_not_le _ _ h]
  rw [heq]
  exact continuous_gluePath (hf i j) (hg i j) (congrFun (congrFun hfg i) j)

/-- Transitivity of path-connectedness in $\mathcal{M}_\epsilon(\mathcal{R}, 2m)$. -/
theorem arePathConnectedInModelR_trans {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} {ε : ℝ}
    {T₁ T₂ T₃ : ModelTripleR C₂ ε}
    (h₁₂ : ArePathConnectedInModelR T₁ T₂) (h₂₃ : ArePathConnectedInModelR T₂ T₃) :
    ArePathConnectedInModelR T₁ T₃ := by
  rw [arePathConnectedInModelR_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨X₁, Y₁, H₁, hX₁c, hY₁c, hH₁c, hM₁, hX₁0, hY₁0, hH₁0, hX₁1, hY₁1, hH₁1⟩ := h₁₂
  obtain ⟨X₂, Y₂, H₂, hX₂c, hY₂c, hH₂c, hM₂, hX₂0, hY₂0, hH₂0, hX₂1, hY₂1, hH₂1⟩ := h₂₃
  refine ⟨gluePath X₁ X₂, gluePath Y₁ Y₂, gluePath H₁ H₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j ↦ continuous_gluePath_matrix hX₁c hX₂c (hX₁1.trans hX₂0.symm) i j
  · exact fun i j ↦ continuous_gluePath_matrix hY₁c hY₂c (hY₁1.trans hY₂0.symm) i j
  · exact fun i j ↦ continuous_gluePath_matrix hH₁c hH₂c (hH₁1.trans hH₂0.symm) i j
  · intro t ht
    by_cases hle : t ≤ 1 / 2
    · rw [gluePath_of_le _ _ hle, gluePath_of_le _ _ hle, gluePath_of_le _ _ hle]
      exact hM₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · rw [gluePath_of_not_le _ _ hle, gluePath_of_not_le _ _ hle, gluePath_of_not_le _ _ hle]
      exact hM₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  · simp [hX₁0]
  · simp [hY₁0]
  · simp [hH₁0]
  · simp [hX₂1]
  · simp [hY₂1]
  · simp [hH₂1]

private lemma continuous_conj_const {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) {M : ℝ → Matrix n n ℂ}
    (hM : ∀ i j, Continuous fun t ↦ M t i j) :
    ∀ i j, Continuous fun t ↦ (A * M t * B) i j := by
  intro i j
  simp only [Matrix.mul_apply]
  fun_prop

/-- The unitary basis change `modelTripleEquiv hC₂ ε` induces a bijection on path components
between $\mathcal{M}_\epsilon(\mathcal{R}, 2m)$ and $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$. -/
theorem arePathConnectedInModelR_iff_modelTripleEquiv {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) {ε : ℝ}
    (T₁ T₂ : ModelTripleR C₂ ε) :
    ArePathConnectedInModelR T₁ T₂ ↔
      ArePathConnectedInModelK (modelTripleEquiv hC₂ ε T₁) (modelTripleEquiv hC₂ ε T₂) := by
  rw [arePathConnectedInModelR_iff, arePathConnectedInModelK_iff]
  let W := basisChangeW C₂
  constructor
  · intro ⟨X, Y, H, hXc, hYc, hHc, hM, hX0, hY0, hH0, hX1, hY1, hH1⟩
    refine ⟨fun t ↦ W * X t * Wᴴ, fun t ↦ W * Y t * Wᴴ, fun t ↦ W * H t * Wᴴ,
      continuous_conj_const W Wᴴ hXc, continuous_conj_const W Wᴴ hYc,
      continuous_conj_const W Wᴴ hHc, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ⟨h1, h2, h3, h4, h5⟩ := hM t ht
      let Tt : ModelTripleR C₂ ε :=
        { X := X t, Y := Y t, H := H t, symm := h1, comm_X_Y := h2,
          comm_H_X := h3, comm_H_Y := h4, invertible := h5 }
      let Tt' := modelTripleEquiv hC₂ ε Tt
      have hXeq : Tt'.X = W * X t * Wᴴ := modelTripleEquiv_apply_X hC₂ ε Tt
      have hYeq : Tt'.Y = W * Y t * Wᴴ := modelTripleEquiv_apply_Y hC₂ ε Tt
      have hHeq : Tt'.H = W * H t * Wᴴ := modelTripleEquiv_apply_H hC₂ ε Tt
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [← hXeq, ← hYeq, ← hHeq]; exact Tt'.symm
      · dsimp only; rw [← hXeq, ← hYeq]; exact Tt'.comm_X_Y
      · dsimp only; rw [← hXeq, ← hHeq]; exact Tt'.comm_H_X
      · dsimp only; rw [← hYeq, ← hHeq]; exact Tt'.comm_H_Y
      · dsimp only; rw [← hXeq, ← hYeq, ← hHeq]; exact Tt'.invertible
    · dsimp only [W]; rw [modelTripleEquiv_apply_X, hX0]
    · dsimp only [W]; rw [modelTripleEquiv_apply_Y, hY0]
    · dsimp only [W]; rw [modelTripleEquiv_apply_H, hH0]
    · dsimp only [W]; rw [modelTripleEquiv_apply_X, hX1]
    · dsimp only [W]; rw [modelTripleEquiv_apply_Y, hY1]
    · dsimp only [W]; rw [modelTripleEquiv_apply_H, hH1]
  · intro ⟨X', Y', H', hXc, hYc, hHc, hM, hX0, hY0, hH0, hX1, hY1, hH1⟩
    refine ⟨fun t ↦ Wᴴ * X' t * W, fun t ↦ Wᴴ * Y' t * W, fun t ↦ Wᴴ * H' t * W,
      continuous_conj_const Wᴴ W hXc, continuous_conj_const Wᴴ W hYc,
      continuous_conj_const Wᴴ W hHc, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ⟨h1, h2, h3, h4, h5⟩ := hM t ht
      let Tt' : ModelTripleK m ε :=
        { X := X' t, Y := Y' t, H := H' t, symm := h1, comm_X_Y := h2,
          comm_H_X := h3, comm_H_Y := h4, invertible := h5 }
      let Tt := (modelTripleEquiv hC₂ ε).symm Tt'
      have hXeq : Tt.X = Wᴴ * X' t * W := modelTripleEquiv_symm_apply_X hC₂ ε Tt'
      have hYeq : Tt.Y = Wᴴ * Y' t * W := modelTripleEquiv_symm_apply_Y hC₂ ε Tt'
      have hHeq : Tt.H = Wᴴ * H' t * W := modelTripleEquiv_symm_apply_H hC₂ ε Tt'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [← hXeq, ← hYeq, ← hHeq]; exact Tt.symm
      · dsimp only; rw [← hXeq, ← hYeq]; exact Tt.comm_X_Y
      · dsimp only; rw [← hXeq, ← hHeq]; exact Tt.comm_H_X
      · dsimp only; rw [← hYeq, ← hHeq]; exact Tt.comm_H_Y
      · dsimp only; rw [← hXeq, ← hYeq, ← hHeq]; exact Tt.invertible
    · have hL := congrArg ModelTripleR.X ((modelTripleEquiv hC₂ ε).symm_apply_apply T₁)
      rw [modelTripleEquiv_symm_apply_X, ← hX0] at hL
      exact hL
    · have hL := congrArg ModelTripleR.Y ((modelTripleEquiv hC₂ ε).symm_apply_apply T₁)
      rw [modelTripleEquiv_symm_apply_Y, ← hY0] at hL
      exact hL
    · have hL := congrArg ModelTripleR.H ((modelTripleEquiv hC₂ ε).symm_apply_apply T₁)
      rw [modelTripleEquiv_symm_apply_H, ← hH0] at hL
      exact hL
    · have hL := congrArg ModelTripleR.X ((modelTripleEquiv hC₂ ε).symm_apply_apply T₂)
      rw [modelTripleEquiv_symm_apply_X, ← hX1] at hL
      exact hL
    · have hL := congrArg ModelTripleR.Y ((modelTripleEquiv hC₂ ε).symm_apply_apply T₂)
      rw [modelTripleEquiv_symm_apply_Y, ← hY1] at hL
      exact hL
    · have hL := congrArg ModelTripleR.H ((modelTripleEquiv hC₂ ε).symm_apply_apply T₂)
      rw [modelTripleEquiv_symm_apply_H, ← hH1] at hL
      exact hL

/-- The positive canonical atomic-limit representative in $\mathcal{M}_0(\mathcal{R}, 2m)$,
obtained by pulling back `canonicalModelKPos m` along `modelTripleEquiv hC₂ 0`. -/
noncomputable def canonicalModelRPos {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) : ModelTripleR C₂ 0 :=
  (modelTripleEquiv hC₂ 0).symm (canonicalModelKPos m)

/-- The negative canonical atomic-limit representative in $\mathcal{M}_0(\mathcal{R}, 2m)$,
obtained by pulling back `canonicalModelKNeg m` along `modelTripleEquiv hC₂ 0`. -/
noncomputable def canonicalModelRNeg {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) : ModelTripleR C₂ 0 :=
  (modelTripleEquiv hC₂ 0).symm (canonicalModelKNeg m)

/-- Definitional unfolding of `canonicalModelRPos`. -/
theorem canonicalModelRPos_def {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) :
    canonicalModelRPos hC₂ = (modelTripleEquiv hC₂ 0).symm (canonicalModelKPos m) := by
  unfold canonicalModelRPos
  rfl

/-- Definitional unfolding of `canonicalModelRNeg`. -/
theorem canonicalModelRNeg_def {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) :
    canonicalModelRNeg hC₂ = (modelTripleEquiv hC₂ 0).symm (canonicalModelKNeg m) := by
  unfold canonicalModelRNeg
  rfl

/-- The $\mathbb{Z}_2$ fragile marker at $E = 0$ of any `T : ModelTripleR C₂ ε` agrees with the
Pfaffian sign of `modelTripleEquiv hC₂ ε T` in $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$. -/
theorem fragileIndex_eq_pfaffianK_sign {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) {ε : ℝ}
    (T : ModelTripleR C₂ ε) :
    let T' := modelTripleEquiv hC₂ ε T
    fragileIndex C₂ hC₂ 0 T.X T.Y T.H T.symm =
      realSignInt (pfaffianK T'.X T'.Y T'.H
        ((isConjSymmetricTriple_iff _ _ _).mp T'.symm).2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp T'.symm).2.2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp T'.symm).2.2.2.2.2).re := by
  intro T'
  rw [fragileIndex_def, pfaffianR_eq_pfaffianK]
  congr 2
  rw [pfaffianK_def, pfaffianK_def]
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
  simp [T']

/-- The fragile invariant of `canonicalModelRPos hC₂` at $E = 0$ equals `1`. -/
@[simp]
theorem fragileIndex_canonicalModelRPos {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) :
    fragileIndex C₂ hC₂ 0 (canonicalModelRPos hC₂).X (canonicalModelRPos hC₂).Y
      (canonicalModelRPos hC₂).H (canonicalModelRPos hC₂).symm = 1 := by
  rw [fragileIndex_eq_pfaffianK_sign]
  have hR : modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂) = canonicalModelKPos m := by
    rw [canonicalModelRPos_def]
    exact (modelTripleEquiv hC₂ 0).apply_symm_apply _
  have hpf : pfaffianK (modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂)).X
      (modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂)).Y
      (modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂)).H
      ((isConjSymmetricTriple_iff _ _ _).mp
        (modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂)).symm).2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp
        (modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂)).symm).2.2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp
        (modelTripleEquiv hC₂ 0 (canonicalModelRPos hC₂)).symm).2.2.2.2.2 = 1 := by
    rw [← pfaffianK_canonicalModelKPos m (hX := ((isConjSymmetricTriple_iff _ _ _).mp
        (canonicalModelKPos m).symm).2.2.2.1)
      (hY := ((isConjSymmetricTriple_iff _ _ _).mp (canonicalModelKPos m).symm).2.2.2.2.1)
      (hH := ((isConjSymmetricTriple_iff _ _ _).mp (canonicalModelKPos m).symm).2.2.2.2.2)]
    rw [pfaffianK_def, pfaffianK_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    simp [hR]
  rw [hpf]
  simp

/-- For every `0 < m`, the fragile invariant of `canonicalModelRNeg hC₂` at $E = 0$ equals `-1`. -/
@[simp]
theorem fragileIndex_canonicalModelRNeg {m : ℕ} (hm : 0 < m)
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) :
    fragileIndex C₂ hC₂ 0 (canonicalModelRNeg hC₂).X (canonicalModelRNeg hC₂).Y
      (canonicalModelRNeg hC₂).H (canonicalModelRNeg hC₂).symm = -1 := by
  rw [fragileIndex_eq_pfaffianK_sign]
  have hR : modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂) = canonicalModelKNeg m := by
    rw [canonicalModelRNeg_def]
    exact (modelTripleEquiv hC₂ 0).apply_symm_apply _
  have hpf : pfaffianK (modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂)).X
      (modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂)).Y
      (modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂)).H
      ((isConjSymmetricTriple_iff _ _ _).mp
        (modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂)).symm).2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp
        (modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂)).symm).2.2.2.2.1
      ((isConjSymmetricTriple_iff _ _ _).mp
        (modelTripleEquiv hC₂ 0 (canonicalModelRNeg hC₂)).symm).2.2.2.2.2 = -1 := by
    rw [← pfaffianK_canonicalModelKNeg hm (hX := ((isConjSymmetricTriple_iff _ _ _).mp
        (canonicalModelKNeg m).symm).2.2.2.1)
      (hY := ((isConjSymmetricTriple_iff _ _ _).mp (canonicalModelKNeg m).symm).2.2.2.2.1)
      (hH := ((isConjSymmetricTriple_iff _ _ _).mp (canonicalModelKNeg m).symm).2.2.2.2.2)]
    rw [pfaffianK_def, pfaffianK_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    simp [hR]
  rw [hpf]
  simp

/-- Every triple `T : ModelTripleR C₂ 0` is path-connected in $\mathcal{M}_0(\mathcal{R}, 2m)$ to
either `canonicalModelRPos hC₂` or `canonicalModelRNeg hC₂`. -/
theorem exists_path_to_canonicalModelR {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (T : ModelTripleR C₂ 0) :
    ArePathConnectedInModelR T (canonicalModelRPos hC₂) ∨
      ArePathConnectedInModelR T (canonicalModelRNeg hC₂) := by
  rw [arePathConnectedInModelR_iff_modelTripleEquiv hC₂,
    arePathConnectedInModelR_iff_modelTripleEquiv hC₂,
    canonicalModelRPos_def, canonicalModelRNeg_def]
  simp only [Equiv.apply_symm_apply]
  exact exists_path_to_canonicalModelK (modelTripleEquiv hC₂ 0 T)

/-- **Complete physical homotopy classification of $\mathcal{M}_0(\mathcal{R}, 2m)$**: two triples
`T₁ T₂ : ModelTripleR C₂ 0` are connected by a path in $\mathcal{M}_0(\mathcal{R}, 2m)$ if and
only if $\zeta_0(T_1) = \zeta_0(T_2)$. -/
theorem arePathConnectedInModelR_zero_iff {m : ℕ}
    {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (T₁ T₂ : ModelTripleR C₂ 0) :
    ArePathConnectedInModelR T₁ T₂ ↔
      fragileIndex C₂ hC₂ 0 T₁.X T₁.Y T₁.H T₁.symm =
        fragileIndex C₂ hC₂ 0 T₂.X T₂.Y T₂.H T₂.symm := by
  rw [arePathConnectedInModelR_iff_modelTripleEquiv hC₂, arePathConnectedInModelK_zero_iff,
    fragileIndex_eq_pfaffianK_sign hC₂ T₁, fragileIndex_eq_pfaffianK_sign hC₂ T₂]

end

end Papers.arxiv_2503_03948
