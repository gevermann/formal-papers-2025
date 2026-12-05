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

public import Papers.arxiv_2503_03948.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Basic

/-!
# Path-Connectedness in $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$ and Diagonal Pfaffian Formula

This module defines path-connectedness in the transformed model spaces
$\mathcal{M}_\epsilon(\mathcal{K}, 2m)$, verifies its equivalence-relation properties via path
reversal and concatenation, proves the exact Pfaffian formula for diagonal triples
$(0, 0, \mathrm{diag}(d))$ in $\mathcal{M}_0(\mathcal{K}, 2m)$, and constructs the canonical
atomic-limit representatives `canonicalModelKPos` and `canonicalModelKNeg` from Supplementary
Section SI.D (Proposition SI.9) of Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of
Fragile Topology Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Section SI.D, Proposition SI.9: `ArePathConnectedInModelK`, `arePathConnectedInModelK_refl`,
  `arePathConnectedInModelK_symm`, `arePathConnectedInModelK_trans`, `pfaffianK_diagonal_triple`,
  `canonicalModelKPos`, `canonicalModelKNeg`, `pfaffianK_canonicalModelKPos`,
  `pfaffianK_canonicalModelKNeg`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### Path-connectedness in $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$ -/

/-- Two triples `T₁ T₂ : ModelTripleK m ε` are path-connected in
$\mathcal{M}_\epsilon(\mathcal{K}, 2m)$ if there is a continuous path of triples in
$\mathcal{M}_\epsilon(\mathcal{K}, 2m)$ on $[0, 1]$ joining `T₁` at `t = 0` to `T₂` at `t = 1`.
-/
def ArePathConnectedInModelK {m : ℕ} {ε : ℝ} (T₁ T₂ : ModelTripleK m ε) : Prop :=
  ∃ (X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
    (∀ i j, Continuous fun t ↦ X t i j) ∧
    (∀ i j, Continuous fun t ↦ Y t i j) ∧
    (∀ i j, Continuous fun t ↦ H t i j) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsConjSymmetricTriple (X t) (Y t) (H t) ∧
      Commute (X t) (Y t) ∧
      ‖H t * X t - X t * H t‖ ≤ ε ∧
      ‖H t * Y t - Y t * H t‖ ≤ ε ∧
      IsUnit (spectralLocalizerOrigin (X t) (Y t) (H t))) ∧
    X 0 = T₁.X ∧ Y 0 = T₁.Y ∧ H 0 = T₁.H ∧
    X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H

/-- Definitional unfolding of `ArePathConnectedInModelK`. -/
theorem arePathConnectedInModelK_def {m : ℕ} {ε : ℝ} (T₁ T₂ : ModelTripleK m ε) :
    ArePathConnectedInModelK T₁ T₂ =
      ∃ (X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        (∀ i j, Continuous fun t ↦ X t i j) ∧
        (∀ i j, Continuous fun t ↦ Y t i j) ∧
        (∀ i j, Continuous fun t ↦ H t i j) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsConjSymmetricTriple (X t) (Y t) (H t) ∧
          Commute (X t) (Y t) ∧
          ‖H t * X t - X t * H t‖ ≤ ε ∧
          ‖H t * Y t - Y t * H t‖ ≤ ε ∧
          IsUnit (spectralLocalizerOrigin (X t) (Y t) (H t))) ∧
        X 0 = T₁.X ∧ Y 0 = T₁.Y ∧ H 0 = T₁.H ∧
        X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H := by
  unfold ArePathConnectedInModelK
  rfl

/-- Characterization of `ArePathConnectedInModelK`. -/
theorem arePathConnectedInModelK_iff {m : ℕ} {ε : ℝ} (T₁ T₂ : ModelTripleK m ε) :
    ArePathConnectedInModelK T₁ T₂ ↔
      ∃ (X Y H : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        (∀ i j, Continuous fun t ↦ X t i j) ∧
        (∀ i j, Continuous fun t ↦ Y t i j) ∧
        (∀ i j, Continuous fun t ↦ H t i j) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsConjSymmetricTriple (X t) (Y t) (H t) ∧
          Commute (X t) (Y t) ∧
          ‖H t * X t - X t * H t‖ ≤ ε ∧
          ‖H t * Y t - Y t * H t‖ ≤ ε ∧
          IsUnit (spectralLocalizerOrigin (X t) (Y t) (H t))) ∧
        X 0 = T₁.X ∧ Y 0 = T₁.Y ∧ H 0 = T₁.H ∧
        X 1 = T₂.X ∧ Y 1 = T₂.Y ∧ H 1 = T₂.H := by
  unfold ArePathConnectedInModelK
  rfl

/-- Extensionality lemma for `ModelTripleK m ε`. -/
theorem modelTripleK_ext {m : ℕ} {ε : ℝ} {T₁ T₂ : ModelTripleK m ε}
    (hX : T₁.X = T₂.X) (hY : T₁.Y = T₂.Y) (hH : T₁.H = T₂.H) : T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [ModelTripleK.mk.injEq]
  exact ⟨hX, hY, hH⟩

/-- Congruence lemma for `pfaffianK`. -/
theorem pfaffianK_eq_of_eq {m : ℕ} {X₁ Y₁ H₁ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hH : H₁ = H₂)
    {hX₁ : X₁ᵀ = -X₁} {hY₁ : Y₁ᵀ = -Y₁} {hH₁ : H₁ᵀ = H₁}
    {hX₂ : X₂ᵀ = -X₂} {hY₂ : Y₂ᵀ = -Y₂} {hH₂ : H₂ᵀ = H₂} :
    pfaffianK X₁ Y₁ H₁ hX₁ hY₁ hH₁ = pfaffianK X₂ Y₂ H₂ hX₂ hY₂ hH₂ := by
  subst hX hY hH
  rfl

/-- Concatenation of two paths `f` and `g` on `[0, 1]`, traversing `f` on `[0, 1/2]` and `g` on
`[1/2, 1]`. -/
noncomputable def gluePath {α : Type*} (f g : ℝ → α) (t : ℝ) : α :=
  by classical exact if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

/-- Definitional unfolding of `gluePath`. -/
theorem gluePath_def {α : Type*} (f g : ℝ → α) (t : ℝ) :
    gluePath f g t = by classical exact if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1) := by
  unfold gluePath
  rfl

/-- On `t ≤ 1 / 2`, `gluePath f g t` evaluates to `f (2 * t)`. -/
theorem gluePath_of_le {α : Type*} (f g : ℝ → α) {t : ℝ} (ht : t ≤ 1 / 2) :
    gluePath f g t = f (2 * t) := by
  rw [gluePath_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- On `¬ t ≤ 1 / 2`, `gluePath f g t` evaluates to `g (2 * t - 1)`. -/
theorem gluePath_of_not_le {α : Type*} (f g : ℝ → α) {t : ℝ} (ht : ¬ t ≤ 1 / 2) :
    gluePath f g t = g (2 * t - 1) := by
  rw [gluePath_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- At `t = 0`, `gluePath f g 0 = f 0`. -/
@[simp]
theorem gluePath_zero {α : Type*} (f g : ℝ → α) : gluePath f g 0 = f 0 := by
  rw [gluePath_of_le f g (by norm_num), mul_zero]

/-- At `t = 1`, `gluePath f g 1 = g 1`. -/
@[simp]
theorem gluePath_one {α : Type*} (f g : ℝ → α) : gluePath f g 1 = g 1 := by
  rw [gluePath_of_not_le f g (by norm_num)]
  norm_num

/-- Continuity of the concatenated path `gluePath f g` when `f 1 = g 0`. -/
theorem continuous_gluePath {α : Type*} [TopologicalSpace α] {f g : ℝ → α}
    (hf : Continuous f) (hg : Continuous g) (hfg : f 1 = g 0) :
    Continuous (gluePath f g) := by
  classical
  have h1 : Continuous fun t : ℝ ↦ f (2 * t) := hf.comp (continuous_const.mul continuous_id)
  have h2 : Continuous fun t : ℝ ↦ g (2 * t - 1) :=
    hg.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hcont : Continuous fun t : ℝ ↦ if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1) :=
    h1.if_le h2 continuous_id continuous_const fun t ht ↦ by
      change t = 1 / 2 at ht
      rw [ht]
      norm_num
      exact hfg
  have heq : gluePath f g = fun t : ℝ ↦ if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1) := by
    ext t
    rw [gluePath_def]
  rw [heq]
  exact hcont

/-- Reflexivity of path-connectedness in $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$. -/
theorem arePathConnectedInModelK_refl {m : ℕ} {ε : ℝ} (T : ModelTripleK m ε) :
    ArePathConnectedInModelK T T :=
  ⟨fun _ ↦ T.X, fun _ ↦ T.Y, fun _ ↦ T.H,
    fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const,
    fun _ _ ↦ ⟨T.symm, T.comm_X_Y, T.comm_H_X, T.comm_H_Y, T.invertible⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Symmetry of path-connectedness in $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$. -/
theorem arePathConnectedInModelK_symm {m : ℕ} {ε : ℝ} {T₁ T₂ : ModelTripleK m ε}
    (h : ArePathConnectedInModelK T₁ T₂) : ArePathConnectedInModelK T₂ T₁ := by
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

/-- Transitivity of path-connectedness in $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$. -/
theorem arePathConnectedInModelK_trans {m : ℕ} {ε : ℝ} {T₁ T₂ T₃ : ModelTripleK m ε}
    (h₁₂ : ArePathConnectedInModelK T₁ T₂) (h₂₃ : ArePathConnectedInModelK T₂ T₃) :
    ArePathConnectedInModelK T₁ T₃ := by
  obtain ⟨X₁, Y₁, H₁, hX₁c, hY₁c, hH₁c, hM₁, hX₁0, hY₁0, hH₁0, hX₁1, hY₁1, hH₁1⟩ := h₁₂
  obtain ⟨X₂, Y₂, H₂, hX₂c, hY₂c, hH₂c, hM₂, hX₂0, hY₂0, hH₂0, hX₂1, hY₂1, hH₂1⟩ := h₂₃
  refine ⟨gluePath X₁ X₂, gluePath Y₁ Y₂, gluePath H₁ H₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have heq : (fun t ↦ gluePath X₁ X₂ t i j) = gluePath (fun t ↦ X₁ t i j) (fun t ↦ X₂ t i j) := by
      ext t; by_cases h : t ≤ 1 / 2
      · rw [gluePath_of_le _ _ h, gluePath_of_le _ _ h]
      · rw [gluePath_of_not_le _ _ h, gluePath_of_not_le _ _ h]
    rw [heq]
    exact continuous_gluePath (hX₁c i j) (hX₂c i j) (congrFun (congrFun (hX₁1.trans hX₂0.symm) i) j)
  · intro i j
    have heq : (fun t ↦ gluePath Y₁ Y₂ t i j) = gluePath (fun t ↦ Y₁ t i j) (fun t ↦ Y₂ t i j) := by
      ext t; by_cases h : t ≤ 1 / 2
      · rw [gluePath_of_le _ _ h, gluePath_of_le _ _ h]
      · rw [gluePath_of_not_le _ _ h, gluePath_of_not_le _ _ h]
    rw [heq]
    exact continuous_gluePath (hY₁c i j) (hY₂c i j) (congrFun (congrFun (hY₁1.trans hY₂0.symm) i) j)
  · intro i j
    have heq : (fun t ↦ gluePath H₁ H₂ t i j) = gluePath (fun t ↦ H₁ t i j) (fun t ↦ H₂ t i j) := by
      ext t; by_cases h : t ≤ 1 / 2
      · rw [gluePath_of_le _ _ h, gluePath_of_le _ _ h]
      · rw [gluePath_of_not_le _ _ h, gluePath_of_not_le _ _ h]
    rw [heq]
    exact continuous_gluePath (hH₁c i j) (hH₂c i j) (congrFun (congrFun (hH₁1.trans hH₂0.symm) i) j)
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

/-! ### Exact Pfaffian of diagonal triples and canonical atomic-limit representatives -/

private def skewOffDiagMat (n : ℕ) (a : Fin n → ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    if h1 : i.1 < n ∧ j.1 = i.1 + n then a ⟨i.1, h1.1⟩
    else if h2 : j.1 < n ∧ i.1 = j.1 + n then -a ⟨j.1, h2.1⟩
    else 0

private lemma isAlternating_skewOffDiagMat (n : ℕ) (a : Fin n → ℂ) :
    (skewOffDiagMat n a).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, skewOffDiagMat, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [skewOffDiagMat, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | rfl

private lemma pfaffian_skewOffDiagMat (n : ℕ) (a : Fin n → ℂ) :
    (isAlternating_skewOffDiagMat n a).pfaffian =
      (-1 : ℂ) ^ (∑ k ∈ Finset.range n, k) * ∏ i : Fin n, a i := by
  induction n with
  | zero =>
    rw [Matrix.IsAlternating.pfaffian_zero]
    simp
  | succ n ih =>
    rw [Matrix.IsAlternating.pfaffian_succ]
    have h0n :
        skewOffDiagMat (n + 1) a 0
            (Fin.cast (by omega) (⟨n, by omega⟩ : Fin (2 * n + 1)).succ) =
          a 0 := by
      simp only [skewOffDiagMat, Matrix.of_apply, Fin.val_zero, Fin.val_cast, Fin.val_succ]
      have h1 : (0 : ℕ) < n + 1 ∧ n + 1 = 0 + (n + 1) := by omega
      simp only [eq_true h1, ↓reduceDIte]
      rfl
    rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (2 * n + 1))]
    · rw [Fin.val_mk, h0n]
      let idx : Fin (2 * n) → Fin (2 * (n + 1)) :=
        fun j ↦ Fin.cast (by omega) ((⟨n, by omega⟩ : Fin (2 * n + 1)).succAbove j).succ
      have hsub :
          ((isAlternating_skewOffDiagMat (n + 1) a).submatrix idx).pfaffian =
            (isAlternating_skewOffDiagMat n (fun i ↦ a i.succ)).pfaffian := by
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
        have hidx (x : Fin (2 * n)) :
            (idx x : ℕ) = if x.1 < n then x.1 + 1 else x.1 + 2 := by
          simp only [idx, Fin.val_cast, Fin.val_succ, Fin.succAbove, Fin.lt_def,
            Fin.val_castSucc]
          split_ifs <;> rfl
        simp only [Matrix.submatrix_apply, skewOffDiagMat, Matrix.of_apply, hidx,
          Fin.cast_refl, id_eq]
        rcases lt_or_ge p.1 n with hp | hp <;> rcases lt_or_ge q.1 n with hq | hq
        · have hp_true : (if p.1 < n then p.1 + 1 else p.1 + 2) = p.1 + 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hp h
          have hq_true : (if q.1 < n then q.1 + 1 else q.1 + 2) = q.1 + 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hq h
          simp only [hp_true, hq_true]
          split_ifs <;> first | rfl | omega
        · have hp_true : (if p.1 < n then p.1 + 1 else p.1 + 2) = p.1 + 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hp h
          have hq_false : (if q.1 < n then q.1 + 1 else q.1 + 2) = q.1 + 2 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hq)
          simp only [hp_true, hq_false]
          by_cases hqp : q.1 = p.1 + n
          · have hL1 : p.1 + 1 < n + 1 ∧ q.1 + 2 = p.1 + 1 + (n + 1) := by omega
            have hR1 : p.1 < n ∧ q.1 = p.1 + n := ⟨hp, hqp⟩
            simp only [eq_true hL1, eq_true hR1, ↓reduceDIte]
            congr 1
          · have hL1 : ¬ (p.1 + 1 < n + 1 ∧ q.1 + 2 = p.1 + 1 + (n + 1)) := by omega
            have hL2 : ¬ (q.1 + 2 < n + 1 ∧ p.1 + 1 = q.1 + 2 + (n + 1)) := by omega
            have hR1 : ¬ (p.1 < n ∧ q.1 = p.1 + n) := by omega
            have hR2 : ¬ (q.1 < n ∧ p.1 = q.1 + n) := by omega
            simp only [eq_false hL1, eq_false hL2, eq_false hR1, eq_false hR2, ↓reduceDIte]
        · have hp_false : (if p.1 < n then p.1 + 1 else p.1 + 2) = p.1 + 2 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)
          have hq_true : (if q.1 < n then q.1 + 1 else q.1 + 2) = q.1 + 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hq h
          simp only [hp_false, hq_true]
          by_cases hpq : p.1 = q.1 + n
          · have hL1 : ¬ (p.1 + 2 < n + 1 ∧ q.1 + 1 = p.1 + 2 + (n + 1)) := by omega
            have hL2 : q.1 + 1 < n + 1 ∧ p.1 + 2 = q.1 + 1 + (n + 1) := by omega
            have hR1 : ¬ (p.1 < n ∧ q.1 = p.1 + n) := by omega
            have hR2 : q.1 < n ∧ p.1 = q.1 + n := ⟨hq, hpq⟩
            simp only [eq_false hL1, eq_true hL2, eq_false hR1, eq_true hR2, ↓reduceDIte]
            congr 2
          · have hL1 : ¬ (p.1 + 2 < n + 1 ∧ q.1 + 1 = p.1 + 2 + (n + 1)) := by omega
            have hL2 : ¬ (q.1 + 1 < n + 1 ∧ p.1 + 2 = q.1 + 1 + (n + 1)) := by omega
            have hR1 : ¬ (p.1 < n ∧ q.1 = p.1 + n) := by omega
            have hR2 : ¬ (q.1 < n ∧ p.1 = q.1 + n) := by omega
            simp only [eq_false hL1, eq_false hL2, eq_false hR1, eq_false hR2, ↓reduceDIte]
        · have hp_false : (if p.1 < n then p.1 + 1 else p.1 + 2) = p.1 + 2 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)
          have hq_false : (if q.1 < n then q.1 + 1 else q.1 + 2) = q.1 + 2 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hq)
          simp only [hp_false, hq_false]
          split_ifs <;> first | rfl | omega
      rw [hsub, ih (fun i ↦ a i.succ), Finset.sum_range_succ, pow_add, Fin.prod_univ_succ]
      ring
    · intro k _ hk
      have hkne : k.1 ≠ n := fun h ↦ hk (Fin.ext h)
      have h1 : ¬ ((0 : ℕ) < n + 1 ∧ k.1 + 1 = 0 + (n + 1)) := by omega
      have h2 : ¬ (k.1 + 1 < n + 1 ∧ 0 = k.1 + 1 + (n + 1)) := by omega
      have h0k : skewOffDiagMat (n + 1) a 0 (Fin.cast (by omega) k.succ) = 0 := by
        simp only [skewOffDiagMat, Matrix.of_apply, Fin.val_zero, Fin.val_cast, Fin.val_succ,
          eq_false h1, eq_false h2, ↓reduceDIte]
      rw [h0k, mul_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma neg_one_pow_sum_range_two_mul (m : ℕ) :
    (-1 : ℂ) ^ (∑ k ∈ Finset.range (2 * m), k) = (-1 : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, pow_add, pow_add, ih]
    have hev : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hod : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev, one_mul]
    rw [hev, hod, pow_succ]
    ring

private lemma div_eq_one_of_le_lt_two_mul {x m : ℕ} (hx1 : 2 * m ≤ x) (hx2 : x < 2 * (2 * m)) :
    x / (2 * m) = 1 := by
  have hm : 0 < 2 * m := by omega
  rw [Nat.div_eq_sub_div hm hx1, Nat.div_eq_of_lt (by omega)]

private lemma mod_eq_sub_of_le_lt_two_mul {x m : ℕ} (hx1 : 2 * m ≤ x) (hx2 : x < 2 * (2 * m)) :
    x % (2 * m) = x - 2 * m := by
  rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]

private lemma pauliBlockEquiv_symm_lt {m : ℕ} {p : Fin (2 * (2 * m))} (hp : p.1 < 2 * m) :
    ((pauliBlockEquiv m).symm p).1 = ⟨p.1, hp⟩ ∧ ((pauliBlockEquiv m).symm p).2 = 0 := by
  rw [pauliBlockEquiv_symm_apply]
  exact ⟨Fin.ext (Nat.mod_eq_of_lt hp), Fin.ext (Nat.div_eq_of_lt hp)⟩

private lemma pauliBlockEquiv_symm_ge {m : ℕ} {p : Fin (2 * (2 * m))} (hp : 2 * m ≤ p.1) :
    ((pauliBlockEquiv m).symm p).1 = ⟨p.1 - 2 * m, by omega⟩ ∧
      ((pauliBlockEquiv m).symm p).2 = 1 := by
  rw [pauliBlockEquiv_symm_apply]
  exact ⟨Fin.ext (mod_eq_sub_of_le_lt_two_mul hp p.2),
    Fin.ext (div_eq_one_of_le_lt_two_mul hp p.2)⟩

/-- **Exact Pfaffian of a diagonal triple** $(0, 0, \mathrm{diag}(d))$ in
$\mathcal{M}_0(\mathcal{K}, 2m)$: under the block-Pauli ordering `pauliBlockEquiv m`,
$\mathrm{Pf}(L_{(0,0,0)}(0, 0, \mathrm{diag}(d))) = \prod_{i=0}^{2m-1} d_i$. -/
theorem pfaffianK_diagonal_triple {m : ℕ} (d : Fin (2 * m) → ℝ)
    {hX : (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᵀ =
      -(0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)}
    {hY : (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᵀ =
      -(0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)}
    {hH : (Matrix.diagonal fun i : Fin (2 * m) ↦ (d i : ℂ))ᵀ =
      Matrix.diagonal fun i : Fin (2 * m) ↦ (d i : ℂ)} :
    pfaffianK (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) 0
        (Matrix.diagonal fun i : Fin (2 * m) ↦ (d i : ℂ)) hX hY hH =
      ∏ i : Fin (2 * m), (d i : ℂ) := by
  let a : Fin (2 * m) → ℂ := fun i ↦ -Complex.I * (d i : ℂ)
  have heq : pfaffianK (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) 0
      (Matrix.diagonal fun i : Fin (2 * m) ↦ (d i : ℂ)) hX hY hH =
      (isAlternating_skewOffDiagMat (2 * m) a).pfaffian := by
    rw [pfaffianK_def]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun p q ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, spectralLocalizerScaled_def,
      Complex.ofReal_zero, Complex.ofReal_one, one_smul, sub_zero, zero_smul,
      Matrix.zero_kronecker, zero_add, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      skewOffDiagMat, Matrix.of_apply, Fin.val_cast, a]
    rcases lt_or_ge p.1 (2 * m) with hp | hp <;> rcases lt_or_ge q.1 (2 * m) with hq | hq
    · obtain ⟨hp1, hp2⟩ := pauliBlockEquiv_symm_lt hp
      obtain ⟨hq1, hq2⟩ := pauliBlockEquiv_symm_lt hq
      rw [hp1, hp2, hq1, hq2]
      split_ifs <;> simp [sigmaY_eq] <;> omega
    · obtain ⟨hp1, hp2⟩ := pauliBlockEquiv_symm_lt hp
      obtain ⟨hq1, hq2⟩ := pauliBlockEquiv_symm_ge hq
      rw [hp1, hp2, hq1, hq2]
      have hsig : sigmaY 0 1 = -Complex.I := by simp [sigmaY_eq]
      rw [hsig]
      by_cases hcond : p.1 < 2 * m ∧ q.1 = p.1 + 2 * m
      · have heq_idx : (⟨p.1, hp⟩ : Fin (2 * m)) = ⟨q.1 - 2 * m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_idx h)]
        split_ifs
        ring
      · have hne_idx : (⟨p.1, hp⟩ : Fin (2 * m)) ≠ ⟨q.1 - 2 * m, by omega⟩ := by
          intro h; apply hcond; exact ⟨hp, by have := congrArg Fin.val h; dsimp at this; omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_idx), zero_mul]
        split_ifs <;> first | rfl | omega
    · obtain ⟨hp1, hp2⟩ := pauliBlockEquiv_symm_ge hp
      obtain ⟨hq1, hq2⟩ := pauliBlockEquiv_symm_lt hq
      rw [hp1, hp2, hq1, hq2]
      have hsig : sigmaY 1 0 = Complex.I := by simp [sigmaY_eq]
      rw [hsig]
      by_cases hcond : q.1 < 2 * m ∧ p.1 = q.1 + 2 * m
      · have heq_idx : (⟨p.1 - 2 * m, by omega⟩ : Fin (2 * m)) = ⟨q.1, hq⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_idx h)]
        split_ifs
        · exfalso; omega
        · have hfin : (⟨q.1, hcond.1⟩ : Fin (2 * m)) = ⟨p.1 - 2 * m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]; ring
      · have hne_idx : (⟨p.1 - 2 * m, by omega⟩ : Fin (2 * m)) ≠ ⟨q.1, hq⟩ := by
          intro h; apply hcond; exact ⟨hq, by have := congrArg Fin.val h; dsimp at this; omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_idx), zero_mul]
        split_ifs <;> first | rfl | omega
    · obtain ⟨hp1, hp2⟩ := pauliBlockEquiv_symm_ge hp
      obtain ⟨hq1, hq2⟩ := pauliBlockEquiv_symm_ge hq
      rw [hp1, hp2, hq1, hq2]
      split_ifs <;> simp [sigmaY_eq] <;> omega
  rw [heq, pfaffian_skewOffDiagMat, neg_one_pow_sum_range_two_mul]
  have hprod : ∏ i : Fin (2 * m), a i = (-Complex.I) ^ (2 * m) * ∏ i : Fin (2 * m), (d i : ℂ) := by
    simp only [a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hI : (-Complex.I) ^ (2 * m) = (-1 : ℂ) ^ m := by
    rw [pow_mul]
    have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [hI2]
  rw [hprod, hI, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Any real diagonal Hamiltonian with `X = Y = 0` is $\mathcal{K}^{(-,-,+)}$-symmetric. -/
theorem isConjSymmetricTriple_diagonal {m : ℕ} (d : Fin (2 * m) → ℝ) :
    IsConjSymmetricTriple (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) 0
      (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
  rw [isConjSymmetricTriple_iff_real_imag]
  refine ⟨by simp [Matrix.IsHermitian], by simp [Matrix.IsHermitian], ?_, by simp, by simp, ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [h, Ne.symm]
  · intro i j
    by_cases h : i = j <;> simp [h]

/-- A diagonal triple `(0, 0, diag(d))` has invertible origin spectral localizer whenever all
diagonal entries `d i` are nonzero. -/
theorem isUnit_spectralLocalizerOrigin_diagonal {m : ℕ} (d : Fin (2 * m) → ℝ)
    (hd : ∀ i, d i ≠ 0) :
    IsUnit (spectralLocalizerOrigin (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) 0
      (Matrix.diagonal fun i ↦ (d i : ℂ))) := by
  obtain ⟨_, _, _, h0, _, hH⟩ :=
    (isConjSymmetricTriple_iff _ _ _).mp (isConjSymmetricTriple_diagonal d)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← pfaffianK_sq_eq_det (0 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) 0
      (Matrix.diagonal fun i ↦ (d i : ℂ)) h0 h0 hH,
    pfaffianK_diagonal_triple]
  rw [sq_eq_zero_iff.ne, Finset.prod_ne_zero_iff]
  intro i _
  exact Complex.ofReal_ne_zero.mpr (hd i)

/-- The positive canonical atomic-limit representative `(0, 0, I)` in
$\mathcal{M}_0(\mathcal{K}, 2m)$. -/
def canonicalModelKPos (m : ℕ) : ModelTripleK m 0 where
  X := 0
  Y := 0
  H := 1
  symm := by
    have h := isConjSymmetricTriple_diagonal (fun _ : Fin (2 * m) ↦ (1 : ℝ))
    simpa using h
  comm_X_Y := Commute.zero_left 0
  comm_H_X := by simp
  comm_H_Y := by simp
  invertible := by
    have h := isUnit_spectralLocalizerOrigin_diagonal (fun _ : Fin (2 * m) ↦ (1 : ℝ))
      (fun _ ↦ one_ne_zero)
    simpa using h

@[simp]
theorem canonicalModelKPos_X (m : ℕ) : (canonicalModelKPos m).X = 0 := by
  unfold canonicalModelKPos
  rfl

@[simp]
theorem canonicalModelKPos_Y (m : ℕ) : (canonicalModelKPos m).Y = 0 := by
  unfold canonicalModelKPos
  rfl

@[simp]
theorem canonicalModelKPos_H (m : ℕ) : (canonicalModelKPos m).H = 1 := by
  unfold canonicalModelKPos
  rfl

/-- The negative canonical atomic-limit representative `(0, 0, \mathrm{diag}(-1, 1, \dots, 1))`
in $\mathcal{M}_0(\mathcal{K}, 2m)$ (coinciding with `canonicalModelKPos 0` when `m = 0`). -/
def canonicalModelKNeg (m : ℕ) : ModelTripleK m 0 where
  X := 0
  Y := 0
  H := Matrix.diagonal fun i : Fin (2 * m) ↦ if i.1 = 0 then (-1 : ℂ) else 1
  symm := by
    have h := isConjSymmetricTriple_diagonal
      (fun i : Fin (2 * m) ↦ if i.1 = 0 then (-1 : ℝ) else 1)
    refine Eq.mp ?_ h
    congr 1; ext i j
    by_cases hij : i = j <;> simp [hij] ; split_ifs <;> simp
  comm_X_Y := Commute.zero_left 0
  comm_H_X := by simp
  comm_H_Y := by simp
  invertible := by
    have h := isUnit_spectralLocalizerOrigin_diagonal
      (fun i : Fin (2 * m) ↦ if i.1 = 0 then (-1 : ℝ) else 1)
      (fun i ↦ by split_ifs <;> norm_num)
    refine Eq.mp ?_ h
    congr 2; ext i j
    by_cases hij : i = j <;> simp [hij] ; split_ifs <;> simp

@[simp]
theorem canonicalModelKNeg_X (m : ℕ) : (canonicalModelKNeg m).X = 0 := by
  unfold canonicalModelKNeg
  rfl

@[simp]
theorem canonicalModelKNeg_Y (m : ℕ) : (canonicalModelKNeg m).Y = 0 := by
  unfold canonicalModelKNeg
  rfl

@[simp]
theorem canonicalModelKNeg_H (m : ℕ) :
    (canonicalModelKNeg m).H =
      Matrix.diagonal fun i : Fin (2 * m) ↦ if i.1 = 0 then (-1 : ℂ) else 1 := by
  unfold canonicalModelKNeg
  rfl

/-- The Pfaffian of `canonicalModelKPos m` equals `1`. -/
theorem pfaffianK_canonicalModelKPos (m : ℕ)
    {hX : (canonicalModelKPos m).Xᵀ = -(canonicalModelKPos m).X}
    {hY : (canonicalModelKPos m).Yᵀ = -(canonicalModelKPos m).Y}
    {hH : (canonicalModelKPos m).Hᵀ = (canonicalModelKPos m).H} :
    pfaffianK (canonicalModelKPos m).X (canonicalModelKPos m).Y (canonicalModelKPos m).H
      hX hY hH = 1 := by
  have hpf := pfaffianK_diagonal_triple (fun _ : Fin (2 * m) ↦ (1 : ℝ))
    (hX := by simp) (hY := by simp) (hH := by simp)
  have heq : (canonicalModelKPos m).H = Matrix.diagonal fun _ : Fin (2 * m) ↦ ((1 : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [pfaffianK_eq_of_eq (canonicalModelKPos_X m) (canonicalModelKPos_Y m) heq
      (hX₂ := by simp) (hY₂ := by simp) (hH₂ := by simp),
    hpf]
  simp

/-- For every `0 < m`, the Pfaffian of `canonicalModelKNeg m` equals `-1`. -/
theorem pfaffianK_canonicalModelKNeg {m : ℕ} (hm : 0 < m)
    {hX : (canonicalModelKNeg m).Xᵀ = -(canonicalModelKNeg m).X}
    {hY : (canonicalModelKNeg m).Yᵀ = -(canonicalModelKNeg m).Y}
    {hH : (canonicalModelKNeg m).Hᵀ = (canonicalModelKNeg m).H} :
    pfaffianK (canonicalModelKNeg m).X (canonicalModelKNeg m).Y (canonicalModelKNeg m).H
      hX hY hH = -1 := by
  let d : Fin (2 * m) → ℝ := fun i ↦ if i.1 = 0 then -1 else 1
  have hpf := pfaffianK_diagonal_triple d
    (hX := by simp) (hY := by simp) (hH := by simp)
  have heq : (canonicalModelKNeg m).H = Matrix.diagonal fun i : Fin (2 * m) ↦ (d i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [canonicalModelKNeg_H, Matrix.diagonal_apply, ↓reduceIte, d]
      split_ifs <;> simp
    · simp [hij]
  have hprod : ∏ i : Fin (2 * m), (d i : ℂ) = -1 := by
    let z : Fin (2 * m) := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
    have hz : (d z : ℂ) = -1 := by simp [d, z]
    have hrest : ∏ i ∈ Finset.univ.erase z, (d i : ℂ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [d, hne]
    rw [hz, hrest, mul_one]
  rw [pfaffianK_eq_of_eq (canonicalModelKNeg_X m) (canonicalModelKNeg_Y m) heq
      (hX₂ := by simp) (hY₂ := by simp) (hH₂ := by simp),
    hpf, hprod]

end

end Papers.arxiv_2503_03948
