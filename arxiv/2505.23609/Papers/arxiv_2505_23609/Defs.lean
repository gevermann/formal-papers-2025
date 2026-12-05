module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.RepresentationTheory.Character.SubgroupProjector
public import PaperLib.RepresentationTheory.Symmetric.TwoLastStabilizer
public import PaperLib.RepresentationTheory.Symmetric.UnitarySpecht
import TauCeti.RepresentationTheory.Symmetric.Partitions

/-!
# Graph Encodings, Multi-Orbit Skew Spectra, Higher Correlations, and Invariance

Graph encodings on $S_n$, Skew Spectra, Multi-Orbit $k$-Correlations and $k$-Spectra, Fourier
bijection, and left-translation invariance for `arXiv:2505.23609v1` (Sections 2.2–2.4, 3, 4.0),
proved under standard Lean axioms. Recovering isomorphism from `graphFunction` requires
`IsLoopless`; `reducedSkewSpectrum` uses $(\rho(g)\tau_H(\rho))^\dagger \rho(g_2)$ matching
`eq: reduced k-spectrum` (see `exists_isomorphic_loopless_unreversedReducedSkewSpectrum_ne`).
-/

public section
open scoped BigOperators InnerProductSpace MonoidAlgebra
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation

/-! ### Part 1: Graph Isomorphism, Single-Orbit Graph Function, and Multi-Orbit Encodings -/
section GraphEncodings
variable {n p d q : ℕ}
/-- Two $n$-vertex matrices $A_1, A_2$ are graph-isomorphic via some $\sigma \in S_n$. -/
def AreGraphIsomorphic (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Perm (Fin n), ∀ i j : Fin n, A₁ i j = A₂ (σ i) (σ j)
theorem areGraphIsomorphic_def (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    AreGraphIsomorphic A₁ A₂ = ∃ σ : Perm (Fin n), ∀ i j : Fin n, A₁ i j = A₂ (σ i) (σ j) := (rfl)
@[simp, grind =] theorem areGraphIsomorphic_iff {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} :
    AreGraphIsomorphic A₁ A₂ ↔ ∃ σ : Perm (Fin n), ∀ i j : Fin n, A₁ i j = A₂ (σ i) (σ j) :=
  Iff.rfl
theorem areGraphIsomorphic_refl (A : Matrix (Fin n) (Fin n) ℂ) :
    AreGraphIsomorphic A A := ⟨1, fun _ _ ↦ rfl⟩
theorem areGraphIsomorphic_symm {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : AreGraphIsomorphic A₁ A₂) : AreGraphIsomorphic A₂ A₁ := by
  obtain ⟨σ, hσ⟩ := h; exact ⟨σ⁻¹, fun i j ↦ by simpa using (hσ (σ⁻¹ i) (σ⁻¹ j)).symm⟩
theorem areGraphIsomorphic_trans {A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ}
    (h₁₂ : AreGraphIsomorphic A₁ A₂) (h₂₃ : AreGraphIsomorphic A₂ A₃) :
    AreGraphIsomorphic A₁ A₃ := by
  obtain ⟨σ₁, hσ₁⟩ := h₁₂; obtain ⟨σ₂, hσ₂⟩ := h₂₃
  exact ⟨σ₂ * σ₁, fun i j ↦ (hσ₁ i j).trans (hσ₂ (σ₁ i) (σ₁ j))⟩
/-- A matrix $A$ is loopless if all its diagonal entries vanish. -/
def IsLoopless (A : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i : Fin n, A i i = 0
theorem isLoopless_def (A : Matrix (Fin n) (Fin n) ℂ) : IsLoopless A = ∀ i, A i i = 0 := (rfl)
@[simp, grind =] theorem isLoopless_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    IsLoopless A ↔ ∀ i : Fin n, A i i = 0 := Iff.rfl
/-- Right invariance on $S_n$ under `Equiv.Perm.finTwoLastStabilizer n`. -/
def IsRightTwoLastInvariant {α : Type*} (f : Perm (Fin n) → α) : Prop :=
  ∀ (g : Perm (Fin n)) (h : Perm.finTwoLastStabilizer n), f (g * h.1) = f g
theorem isRightTwoLastInvariant_def {α : Type*} (f : Perm (Fin n) → α) :
    IsRightTwoLastInvariant f =
      ∀ (g : Perm (Fin n)) (h : Perm.finTwoLastStabilizer n), f (g * h.1) = f g := (rfl)
@[simp, grind =] theorem isRightTwoLastInvariant_iff {α : Type*} {f : Perm (Fin n) → α} :
    IsRightTwoLastInvariant f ↔
      ∀ (g : Perm (Fin n)) (h : Perm.finTwoLastStabilizer n), f (g * h.1) = f g := Iff.rfl
theorem isRightTwoLastInvariant_pi_iff {α : Type*} {f : Perm (Fin n) → Fin d → α} :
    IsRightTwoLastInvariant f ↔ ∀ i : Fin d, IsRightTwoLastInvariant (fun g ↦ f g i) :=
  ⟨fun hf i g h ↦ congrFun (hf g h) i, fun hf g h ↦ funext fun i ↦ hf i g h⟩
/-- Left-translation equivalence $f_1(g) = f_2(\sigma g)$ for some fixed $\sigma \in G$. -/
def AreLeftTranslateEquiv {α G : Type*} [Group G] (f₁ f₂ : G → α) : Prop :=
  ∃ σ : G, ∀ g : G, f₁ g = f₂ (σ * g)
theorem areLeftTranslateEquiv_def {α G : Type*} [Group G] (f₁ f₂ : G → α) :
    AreLeftTranslateEquiv f₁ f₂ = ∃ σ : G, ∀ g : G, f₁ g = f₂ (σ * g) := (rfl)
@[simp, grind =] theorem areLeftTranslateEquiv_iff {α G : Type*} [Group G] {f₁ f₂ : G → α} :
    AreLeftTranslateEquiv f₁ f₂ ↔ ∃ σ : G, ∀ g : G, f₁ g = f₂ (σ * g) := Iff.rfl
theorem areLeftTranslateEquiv_symm {α G : Type*} [Group G] {f₁ f₂ : G → α}
    (h : AreLeftTranslateEquiv f₁ f₂) : AreLeftTranslateEquiv f₂ f₁ := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ⁻¹, fun g ↦ by have hg := hσ (σ⁻¹ * g); rw [mul_inv_cancel_left] at hg; exact hg.symm⟩
private lemma exists_perm_sub_one_sub_two (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    ∃ g : Perm (Fin n), g ⟨n - 1, by omega⟩ = u ∧ g ⟨n - 2, by omega⟩ = v := by
  obtain ⟨h2, h1⟩ := Perm.leftCosetEquivDistinctPair_symm_apply_pair n hn v u huv.symm
  exact ⟨_, h1, h2⟩
section SingleGraphFn
variable (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
/-- Single-orbit graph function $f_A(g) = A_{g(n-1), g(n-2)}$ on $S_n$ ($n \ge 2$). -/
def graphFunction (g : Perm (Fin n)) : ℂ := A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
theorem graphFunction_def :
    graphFunction hn A = fun g ↦ A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := (rfl)
@[simp, grind =] theorem graphFunction_apply (g : Perm (Fin n)) :
    graphFunction hn A g = A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := (rfl)
theorem isRightTwoLastInvariant_graphFunction : IsRightTwoLastInvariant (graphFunction hn A) :=
  fun g h ↦ by simp only [graphFunction_apply, Perm.mul_apply,
    Perm.finTwoLastStabilizer_apply_sub_one (by omega) h.2,
    Perm.finTwoLastStabilizer_apply_sub_two hn h.2]
theorem card_image_graphFunction_le_mul [DecidableEq ℂ] :
    (Finset.univ.image (graphFunction hn A)).card ≤ n * (n - 1) := by
  let pairFn : {p : Fin n × Fin n // p.1 ≠ p.2} → ℂ := fun p ↦ A p.1.2 p.1.1
  have hsub : Finset.univ.image (graphFunction hn A) ⊆ Finset.univ.image pairFn := by
    intro z hz; obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨⟨(g ⟨n - 2, by omega⟩, g ⟨n - 1, by omega⟩), fun h ↦ ?_⟩,
      Finset.mem_univ _, rfl⟩
    have hval := congrArg Fin.val (g.injective h); simp only at hval; omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_image_le (f := pairFn)).trans ?_)
  rw [Finset.card_univ, Fintype.card_congr (Perm.leftCosetEquivDistinctPair n hn).symm,
    Perm.card_quotient_finTwoLastStabilizer n hn]
theorem card_image_graphFunction_le_sq [DecidableEq ℂ] :
    (Finset.univ.image (graphFunction hn A)).card ≤ n ^ 2 :=
  (card_image_graphFunction_le_mul hn A).trans <| by
    rw [sq]; exact Nat.mul_le_mul_left n (by omega)
/-- Two-orbit graph encoding separating off-diagonal edges ($i = 0$) and self-loops ($i = 1$). -/
def selfLoopOrbitFunction (g : Perm (Fin n)) (i : Fin 2) : ℂ :=
  if i = 0 then A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
  else A (g ⟨n - 1, by omega⟩) (g ⟨n - 1, by omega⟩)
theorem selfLoopOrbitFunction_def : selfLoopOrbitFunction hn A = fun g i ↦
    if i = 0 then A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
    else A (g ⟨n - 1, by omega⟩) (g ⟨n - 1, by omega⟩) := (rfl)
@[simp, grind =] theorem selfLoopOrbitFunction_apply (g : Perm (Fin n)) (i : Fin 2) :
    selfLoopOrbitFunction hn A g i = if i = 0 then A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
      else A (g ⟨n - 1, by omega⟩) (g ⟨n - 1, by omega⟩) := (rfl)
theorem isRightTwoLastInvariant_selfLoopOrbitFunction :
    IsRightTwoLastInvariant (selfLoopOrbitFunction hn A) := by
  rw [isRightTwoLastInvariant_pi_iff]; intro i g h
  simp only [selfLoopOrbitFunction_apply, Perm.mul_apply,
    Perm.finTwoLastStabilizer_apply_sub_one (by omega) h.2,
    Perm.finTwoLastStabilizer_apply_sub_two hn h.2]
end SingleGraphFn
theorem areLeftTranslateEquiv_graphFunction_of_areGraphIsomorphic (hn : 2 ≤ n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (h : AreGraphIsomorphic A₁ A₂) :
    AreLeftTranslateEquiv (graphFunction hn A₁) (graphFunction hn A₂) := by
  obtain ⟨σ, hσ⟩ := h; exact ⟨σ, fun g ↦ hσ (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)⟩
/-- For loopless graphs ($n \ge 2$), isomorphism matches left-translate equivalence. -/
theorem areGraphIsomorphic_iff_areLeftTranslateEquiv_graphFunction (hn : 2 ≤ n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (h₁ : IsLoopless A₁) (h₂ : IsLoopless A₂) :
    AreGraphIsomorphic A₁ A₂ ↔
      AreLeftTranslateEquiv (graphFunction hn A₁) (graphFunction hn A₂) := by
  refine ⟨areLeftTranslateEquiv_graphFunction_of_areGraphIsomorphic hn, fun ⟨σ, hσ⟩ ↦ ⟨σ, ?_⟩⟩
  intro i j; by_cases hij : i = j
  · subst hij; exact (h₁ i).trans (h₂ (σ i)).symm
  · obtain ⟨g, hgi, hgj⟩ := exists_perm_sub_one_sub_two hn hij
    have hg := hσ g; simp only [graphFunction_apply, Perm.mul_apply, hgi, hgj] at hg; exact hg
/-- Arbitrary matrix isomorphism ($n \ge 2$) matches `selfLoopOrbitFunction` equivalence. -/
theorem areGraphIsomorphic_iff_areLeftTranslateEquiv_selfLoopOrbitFunction (hn : 2 ≤ n)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) : AreGraphIsomorphic A₁ A₂ ↔
      AreLeftTranslateEquiv (selfLoopOrbitFunction hn A₁) (selfLoopOrbitFunction hn A₂) := by
  constructor
  · rintro ⟨σ, hσ⟩; refine ⟨σ, fun g ↦ funext fun i ↦ ?_⟩
    simp only [selfLoopOrbitFunction_apply, Perm.mul_apply]; split_ifs <;> exact hσ _ _
  · rintro ⟨σ, hσ⟩; refine ⟨σ, fun i j ↦ ?_⟩; by_cases hij : i = j
    · subst hij; have hg := congrFun (hσ (swap ⟨n - 1, by omega⟩ i)) 1
      simp only [selfLoopOrbitFunction_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Perm.mul_apply, Equiv.swap_apply_left] at hg; exact hg
    · obtain ⟨g, hgi, hgj⟩ := exists_perm_sub_one_sub_two hn hij; have hg := congrFun (hσ g) 0
      simpa only [selfLoopOrbitFunction_apply, ↓reduceIte, Perm.mul_apply, hgi, hgj] using hg
/-- Simultaneous isomorphism of node-attributed graphs $(X_1, A_1)$ and $(X_2, A_2)$. -/
def AreNodeFeaturedIsomorphic (X₁ : Matrix (Fin p) (Fin n) ℂ) (A₁ : Matrix (Fin n) (Fin n) ℂ)
    (X₂ : Matrix (Fin p) (Fin n) ℂ) (A₂ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Perm (Fin n),
    (∀ (k : Fin p) (v : Fin n), X₁ k v = X₂ k (σ v)) ∧ ∀ u v : Fin n, A₁ u v = A₂ (σ u) (σ v)
theorem areNodeFeaturedIsomorphic_def (X₁ : Matrix (Fin p) (Fin n) ℂ)
    (A₁ : Matrix (Fin n) (Fin n) ℂ) (X₂ : Matrix (Fin p) (Fin n) ℂ)
    (A₂ : Matrix (Fin n) (Fin n) ℂ) : AreNodeFeaturedIsomorphic X₁ A₁ X₂ A₂ = ∃ σ : Perm (Fin n),
      (∀ k v, X₁ k v = X₂ k (σ v)) ∧ ∀ u v, A₁ u v = A₂ (σ u) (σ v) := (rfl)
@[simp, grind =] theorem areNodeFeaturedIsomorphic_iff {X₁ X₂ : Matrix (Fin p) (Fin n) ℂ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} : AreNodeFeaturedIsomorphic X₁ A₁ X₂ A₂ ↔
      ∃ σ : Perm (Fin n), (∀ k v, X₁ k v = X₂ k (σ v)) ∧ ∀ u v, A₁ u v = A₂ (σ u) (σ v) := Iff.rfl
section NodeFeatFn
variable (hn : 2 ≤ n) (X : Matrix (Fin p) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
/-- $(p + 1)$-orbit encoding combining $p$ node features ($i < p$) with adjacency ($i = p$). -/
def nodeFeatureOrbitFunction (g : Perm (Fin n)) (i : Fin (p + 1)) : ℂ :=
  if h : i.1 < p then X ⟨i.1, h⟩ (g ⟨n - 1, by omega⟩)
  else A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
theorem nodeFeatureOrbitFunction_def : nodeFeatureOrbitFunction hn X A = fun g i ↦
    if h : i.1 < p then X ⟨i.1, h⟩ (g ⟨n - 1, by omega⟩)
    else A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := (rfl)
@[simp, grind =] theorem nodeFeatureOrbitFunction_apply (g : Perm (Fin n)) (i : Fin (p + 1)) :
    nodeFeatureOrbitFunction hn X A g i = if h : i.1 < p then X ⟨i.1, h⟩ (g ⟨n - 1, by omega⟩)
      else A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := (rfl)
theorem isRightTwoLastInvariant_nodeFeatureOrbitFunction :
    IsRightTwoLastInvariant (nodeFeatureOrbitFunction hn X A) := by
  rw [isRightTwoLastInvariant_pi_iff]; intro i g h
  simp only [nodeFeatureOrbitFunction_apply, Perm.mul_apply,
    Perm.finTwoLastStabilizer_apply_sub_one (by omega) h.2,
    Perm.finTwoLastStabilizer_apply_sub_two hn h.2]
end NodeFeatFn
theorem areLeftTranslateEquiv_nodeFeatureOrbitFunction_of_areNodeFeaturedIsomorphic (hn : 2 ≤ n)
    {X₁ X₂ : Matrix (Fin p) (Fin n) ℂ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h : AreNodeFeaturedIsomorphic X₁ A₁ X₂ A₂) : AreLeftTranslateEquiv
      (nodeFeatureOrbitFunction hn X₁ A₁) (nodeFeatureOrbitFunction hn X₂ A₂) := by
  obtain ⟨σ, hX, hA⟩ := h; refine ⟨σ, fun g ↦ funext fun i ↦ ?_⟩
  if hi : i.1 < p then simp [hi, hX] else simp [hi, hA]
theorem areNodeFeaturedIsomorphic_iff_areLeftTranslateEquiv_nodeFeatureOrbitFunction (hn : 2 ≤ n)
    {X₁ X₂ : Matrix (Fin p) (Fin n) ℂ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsLoopless A₁) (h₂ : IsLoopless A₂) : AreNodeFeaturedIsomorphic X₁ A₁ X₂ A₂ ↔
      AreLeftTranslateEquiv
        (nodeFeatureOrbitFunction hn X₁ A₁) (nodeFeatureOrbitFunction hn X₂ A₂) := by
  refine ⟨areLeftTranslateEquiv_nodeFeatureOrbitFunction_of_areNodeFeaturedIsomorphic hn, ?_⟩
  rintro ⟨σ, hσ⟩; refine ⟨σ, fun k v ↦ ?_, fun u v ↦ ?_⟩
  · have hg := congrFun (hσ (swap ⟨n - 1, by omega⟩ v)) k.castSucc
    simpa only [nodeFeatureOrbitFunction_apply, Fin.val_castSucc, k.isLt, ↓reduceDIte,
      Perm.mul_apply, Equiv.swap_apply_left, Fin.eta] using hg
  · by_cases huv : u = v
    · subst huv; exact (h₁ u).trans (h₂ (σ u)).symm
    · obtain ⟨g, hgu, hgv⟩ := exists_perm_sub_one_sub_two hn huv
      have hg := congrFun (hσ g) (Fin.last p)
      simpa only [nodeFeatureOrbitFunction_apply, Fin.val_last, lt_irrefl, ↓reduceDIte,
        Perm.mul_apply, hgu, hgv] using hg
/-- Simultaneous isomorphism of $d$-layer / edge-attributed graphs. -/
def AreMultilayerIsomorphic (A₁ A₂ : Fin d → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Perm (Fin n), ∀ (l : Fin d) (u v : Fin n), A₁ l u v = A₂ l (σ u) (σ v)
theorem areMultilayerIsomorphic_def (A₁ A₂ : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    AreMultilayerIsomorphic A₁ A₂ = ∃ σ : Perm (Fin n), ∀ l u v, A₁ l u v = A₂ l (σ u) (σ v) :=
  (rfl)
@[simp, grind =] theorem areMultilayerIsomorphic_iff {A₁ A₂ : Fin d → Matrix (Fin n) (Fin n) ℂ} :
    AreMultilayerIsomorphic A₁ A₂ ↔ ∃ σ : Perm (Fin n), ∀ l u v, A₁ l u v = A₂ l (σ u) (σ v) :=
  Iff.rfl
section EdgeFeatFn
variable (hn : 2 ≤ n) (A : Fin d → Matrix (Fin n) (Fin n) ℂ)
/-- Multi-orbit encoding for edge-attributed and multilayer graphs ($n \ge 2$). -/
def edgeFeatureOrbitFunction (g : Perm (Fin n)) (i : Fin d) : ℂ :=
  A i (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
theorem edgeFeatureOrbitFunction_def : edgeFeatureOrbitFunction hn A =
    fun g i ↦ A i (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := (rfl)
@[simp, grind =] theorem edgeFeatureOrbitFunction_apply (g : Perm (Fin n)) (i : Fin d) :
    edgeFeatureOrbitFunction hn A g i = A i (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := (rfl)
theorem isRightTwoLastInvariant_edgeFeatureOrbitFunction :
    IsRightTwoLastInvariant (edgeFeatureOrbitFunction hn A) := by
  rw [isRightTwoLastInvariant_pi_iff]; intro i g h
  simp only [edgeFeatureOrbitFunction_apply, Perm.mul_apply,
    Perm.finTwoLastStabilizer_apply_sub_one (by omega) h.2,
    Perm.finTwoLastStabilizer_apply_sub_two hn h.2]
end EdgeFeatFn
theorem areLeftTranslateEquiv_edgeFeatureOrbitFunction_of_areMultilayerIsomorphic (hn : 2 ≤ n)
    {A₁ A₂ : Fin d → Matrix (Fin n) (Fin n) ℂ} (h : AreMultilayerIsomorphic A₁ A₂) :
    AreLeftTranslateEquiv (edgeFeatureOrbitFunction hn A₁) (edgeFeatureOrbitFunction hn A₂) := by
  obtain ⟨σ, hσ⟩ := h; exact ⟨σ, fun g ↦ funext fun i ↦ hσ i _ _⟩
theorem areMultilayerIsomorphic_iff_areLeftTranslateEquiv_edgeFeatureOrbitFunction (hn : 2 ≤ n)
    {A₁ A₂ : Fin d → Matrix (Fin n) (Fin n) ℂ} (h₁ : ∀ l, IsLoopless (A₁ l))
    (h₂ : ∀ l, IsLoopless (A₂ l)) : AreMultilayerIsomorphic A₁ A₂ ↔ AreLeftTranslateEquiv
      (edgeFeatureOrbitFunction hn A₁) (edgeFeatureOrbitFunction hn A₂) := by
  refine ⟨areLeftTranslateEquiv_edgeFeatureOrbitFunction_of_areMultilayerIsomorphic hn, ?_⟩
  rintro ⟨σ, hσ⟩; refine ⟨σ, fun l u v ↦ ?_⟩; by_cases huv : u = v
  · subst huv; exact (h₁ l u).trans (h₂ l (σ u)).symm
  · obtain ⟨g, hgu, hgv⟩ := exists_perm_sub_one_sub_two hn huv; have hg := congrFun (hσ g) l
    simpa only [edgeFeatureOrbitFunction_apply, Perm.mul_apply, hgu, hgv] using hg
section IncidenceFn
variable (hn : 1 ≤ n) (H : Matrix (Fin d) (Fin n) ℂ)
/-- Node-hyperedge incidence encoding $f_i(g) = H_{i, g(n-1)}$ on $S_n$ ($1 \le n$). -/
def hypergraphIncidenceOrbitFunction (g : Perm (Fin n)) (i : Fin d) : ℂ :=
  H i (g ⟨n - 1, by omega⟩)
theorem hypergraphIncidenceOrbitFunction_def :
    hypergraphIncidenceOrbitFunction hn H = fun g i ↦ H i (g ⟨n - 1, by omega⟩) := (rfl)
@[simp, grind =] theorem hypergraphIncidenceOrbitFunction_apply (g : Perm (Fin n)) (i : Fin d) :
    hypergraphIncidenceOrbitFunction hn H g i = H i (g ⟨n - 1, by omega⟩) := (rfl)
theorem isRightTwoLastInvariant_hypergraphIncidenceOrbitFunction :
    IsRightTwoLastInvariant (hypergraphIncidenceOrbitFunction hn H) := by
  rw [isRightTwoLastInvariant_pi_iff]; intro i g h
  simp only [hypergraphIncidenceOrbitFunction_apply, Perm.mul_apply,
    Perm.finTwoLastStabilizer_apply_sub_one hn h.2]
end IncidenceFn
theorem hypergraphIncidenceOrbitFunction_mul_finLastStabilizer {m : ℕ}
    (H : Matrix (Fin d) (Fin (m + 1)) ℂ) (g : Perm (Fin (m + 1))) (h : Perm.finLastStabilizer m) :
    hypergraphIncidenceOrbitFunction (by omega) H (g * h.1) =
      hypergraphIncidenceOrbitFunction (by omega) H g := by
  ext i; simp only [hypergraphIncidenceOrbitFunction_apply, Perm.mul_apply]
  rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp),
    Perm.mem_finLastStabilizer_iff.mp h.2]
theorem hypergraphIncidenceOrbitFunction_leftTranslate (hn : 1 ≤ n)
    {H₁ H₂ : Matrix (Fin d) (Fin n) ℂ} {σ : Perm (Fin n)}
    (hσ : ∀ (e : Fin d) (v : Fin n), H₁ e v = H₂ e (σ v)) (g : Perm (Fin n)) :
    hypergraphIncidenceOrbitFunction hn H₁ g = hypergraphIncidenceOrbitFunction hn H₂ (σ * g) :=
  funext fun e ↦ hσ e (g ⟨n - 1, by omega⟩)
/-- Subgroup of permutations of `Fin n` fixing the last $q$ indices $\{x \mid n - q \le x\}$. -/
def finLastQStabilizer (n q : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ x : Fin n, n - q ≤ x.1 → σ x = x}
  mul_mem' {σ τ} hσ hτ x hx := by rw [Perm.mul_apply, hτ x hx, hσ x hx]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ x hx := Perm.inv_eq_iff_eq.mpr (hσ x hx).symm
theorem finLastQStabilizer_def (n q : ℕ) : finLastQStabilizer n q =
    { carrier := {σ | ∀ x : Fin n, n - q ≤ x.1 → σ x = x}
      mul_mem' := fun {σ τ} hσ hτ x hx ↦ by rw [Perm.mul_apply, hτ x hx, hσ x hx]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun {σ} hσ x hx ↦ Perm.inv_eq_iff_eq.mpr (hσ x hx).symm } := (rfl)
@[simp, grind =] theorem mem_finLastQStabilizer_iff {σ : Perm (Fin n)} :
    σ ∈ finLastQStabilizer n q ↔ ∀ x : Fin n, n - q ≤ x.1 → σ x = x := Iff.rfl
/-- Order-$q$ hypergraph adjacency-tensor function on $S_n / S_{n-q}$ ($q \le n$). -/
def hypergraphTensorFunction (hq : q ≤ n) (A : (Fin q → Fin n) → ℂ) (g : Perm (Fin n)) : ℂ :=
  A (fun r ↦ g ⟨n - 1 - r.1, by omega⟩)
theorem hypergraphTensorFunction_def (hq : q ≤ n) (A : (Fin q → Fin n) → ℂ) :
    hypergraphTensorFunction hq A = fun g ↦ A (fun r ↦ g ⟨n - 1 - r.1, by omega⟩) := (rfl)
@[simp, grind =] theorem hypergraphTensorFunction_apply (hq : q ≤ n) (A : (Fin q → Fin n) → ℂ)
    (g : Perm (Fin n)) :
    hypergraphTensorFunction hq A g = A (fun r ↦ g ⟨n - 1 - r.1, by omega⟩) := (rfl)
theorem hypergraphTensorFunction_mul_finLastQStabilizer (hq : q ≤ n)
    (A : (Fin q → Fin n) → ℂ) (g : Perm (Fin n)) (h : finLastQStabilizer n q) :
    hypergraphTensorFunction hq A (g * h.1) = hypergraphTensorFunction hq A g := by
  simp only [hypergraphTensorFunction_apply, Perm.mul_apply]
  exact congrArg A (funext fun r ↦ congrArg g (h.2 ⟨n - 1 - r.1, by omega⟩ (by simp; omega)))
theorem hypergraphTensorFunction_leftTranslate (hq : q ≤ n) {A₁ A₂ : (Fin q → Fin n) → ℂ}
    {σ : Perm (Fin n)} (hσ : ∀ idx : Fin q → Fin n, A₁ idx = A₂ (σ ∘ idx)) (g : Perm (Fin n)) :
    hypergraphTensorFunction hq A₁ g = hypergraphTensorFunction hq A₂ (σ * g) :=
  hσ (fun r ↦ g ⟨n - 1 - r.1, by omega⟩)
end GraphEncodings

/-! ### Part 2: Skew Spectrum, Reduced Skew Spectrum, and Multi-Orbit Skew Spectrum -/
section SkewRFactor
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  (f : G → ℂ) (g₁ : G) (ρ : Representation ℂ G V)
/-- Auxiliary Fourier factor $\widehat{r}(g_1, \rho)$ of the Skew Spectrum. -/
noncomputable def skewRFactor : V →ₗ[ℂ] V :=
  normalizedFourierTransform (fun g ↦ f g * f (g * g₁)) ρ
theorem skewRFactor_def :
    skewRFactor f g₁ ρ = normalizedFourierTransform (fun g ↦ f g * f (g * g₁)) ρ := (rfl)
@[simp, grind =] theorem skewRFactor_apply (v : V) :
    skewRFactor f g₁ ρ v = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (f g * f (g * g₁)) • ρ g v := by
  simp [skewRFactor_def]
end SkewRFactor
section SkewSpectra
variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
private lemma adjoint_normalizedFourierTransform_of_im_eq_zero {h : G → ℂ}
    (hh : ∀ g : G, (h g).im = 0) (ρ : Representation ℂ G V) :
    (normalizedFourierTransform h ρ).adjoint =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, h g • (ρ g).adjoint := by
  have heq : normalizedFourierTransform h ρ = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, h g • ρ g := by
    ext v; simp [LinearMap.sum_apply]
  rw [heq, map_smulₛₗ LinearMap.adjoint, map_sum LinearMap.adjoint, map_inv₀, map_natCast]
  exact congrArg _ (Finset.sum_congr rfl fun g _ ↦ by
    rw [map_smulₛₗ LinearMap.adjoint, Complex.conj_eq_iff_im.mpr (hh g)])
private lemma adjoint_normalizedFourierTransform_comp_of_im_eq_zero {h₁ : G → ℂ}
    (hh₁ : ∀ g : G, (h₁ g).im = 0) (h₂ : G → ℂ) (ρ : Representation ℂ G V) (P : V →ₗ[ℂ] V) :
    (normalizedFourierTransform h₁ ρ ∘ₗ P).adjoint ∘ₗ normalizedFourierTransform h₂ ρ =
      ((Fintype.card G : ℂ) ^ 2)⁻¹ •
        ∑ g : G, ∑ g₂ : G, (h₁ g * h₂ g₂) • ((ρ g ∘ₗ P).adjoint ∘ₗ ρ g₂) := by
  ext v; rw [LinearMap.comp_apply, LinearMap.adjoint_comp,
    adjoint_normalizedFourierTransform_of_im_eq_zero hh₁ ρ, normalizedFourierTransform_apply]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    LinearMap.adjoint_comp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
  congr 1; rw [sq, mul_inv]; ring
private lemma im_mul_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]
section SingleOrbitSkew
variable (f : G → ℂ) (g₁ : G) (ρ : Representation ℂ G V)
/-- Skew Spectrum double-sum operator on $(G, \rho)$. -/
noncomputable def skewSpectrum : V →ₗ[ℂ] V := ((Fintype.card G : ℂ) ^ 2)⁻¹ •
  ∑ g : G, ∑ g₂ : G, (f g * f (g * g₁) * f g₂) • ((ρ g).adjoint ∘ₗ ρ g₂)
theorem skewSpectrum_def : skewSpectrum f g₁ ρ = ((Fintype.card G : ℂ) ^ 2)⁻¹ •
    ∑ g : G, ∑ g₂ : G, (f g * f (g * g₁) * f g₂) • ((ρ g).adjoint ∘ₗ ρ g₂) := (rfl)
@[simp, grind =] theorem skewSpectrum_apply (v : V) : skewSpectrum f g₁ ρ v =
    ((Fintype.card G : ℂ) ^ 2)⁻¹ •
      ∑ g : G, ∑ g₂ : G, (f g * f (g * g₁) * f g₂) • (ρ g).adjoint (ρ g₂ v) := by
  simp [skewSpectrum_def, LinearMap.sum_apply]
/-- Subgroup-reduced Skew Spectrum operator with factor order $(\rho(g)\tau_H(\rho))^\dagger$. -/
noncomputable def reducedSkewSpectrum (H : Subgroup G) [Fintype H] : V →ₗ[ℂ] V :=
  ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ g : G, ∑ g₂ : G, (f g * f (g * g₁) * f g₂) •
    ((ρ g ∘ₗ subgroupTrivialProjector ρ H).adjoint ∘ₗ ρ g₂)
theorem reducedSkewSpectrum_def (H : Subgroup G) [Fintype H] :
    reducedSkewSpectrum f g₁ ρ H = ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ g : G, ∑ g₂ : G,
      (f g * f (g * g₁) * f g₂) • ((ρ g ∘ₗ subgroupTrivialProjector ρ H).adjoint ∘ₗ ρ g₂) := (rfl)
@[simp, grind =] theorem reducedSkewSpectrum_apply (H : Subgroup G) [Fintype H] (v : V) :
    reducedSkewSpectrum f g₁ ρ H v = ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ g : G, ∑ g₂ : G,
      (f g * f (g * g₁) * f g₂) • (ρ g ∘ₗ subgroupTrivialProjector ρ H).adjoint (ρ g₂ v) := by
  simp [reducedSkewSpectrum_def, LinearMap.sum_apply]
theorem reducedSkewSpectrum_eq_subgroupTrivialProjector_comp
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H] :
    reducedSkewSpectrum f g₁ ρ H = subgroupTrivialProjector ρ H ∘ₗ skewSpectrum f g₁ ρ := by
  ext v; simp [reducedSkewSpectrum_apply, skewSpectrum_apply, map_sum, LinearMap.adjoint_comp,
    adjoint_subgroupTrivialProjector ρ H hunit]
/-- Literal unreversed double sum with factor order $\rho(g)^\dagger \tau_H(\rho)^\dagger$. -/
noncomputable def unreversedReducedSkewSpectrum (H : Subgroup G) [Fintype H] : V →ₗ[ℂ] V :=
  ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ g : G, ∑ g₂ : G, (f g * f (g * g₁) * f g₂) •
    ((ρ g).adjoint ∘ₗ (subgroupTrivialProjector ρ H).adjoint ∘ₗ ρ g₂)
theorem unreversedReducedSkewSpectrum_def (H : Subgroup G) [Fintype H] :
    unreversedReducedSkewSpectrum f g₁ ρ H = ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ g : G, ∑ g₂ : G,
      (f g * f (g * g₁) * f g₂) •
        ((ρ g).adjoint ∘ₗ (subgroupTrivialProjector ρ H).adjoint ∘ₗ ρ g₂) := (rfl)
@[simp, grind =] theorem unreversedReducedSkewSpectrum_apply (H : Subgroup G) [Fintype H]
    (v : V) : unreversedReducedSkewSpectrum f g₁ ρ H v = ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ g : G,
      ∑ g₂ : G, (f g * f (g * g₁) * f g₂) •
        (ρ g).adjoint ((subgroupTrivialProjector ρ H).adjoint (ρ g₂ v)) := by
  simp [unreversedReducedSkewSpectrum_def, LinearMap.sum_apply]
end SingleOrbitSkew
theorem skewSpectrum_eq_adjoint_skewRFactor_comp_of_im_eq_zero {f : G → ℂ}
    (hf : ∀ g : G, (f g).im = 0) (g₁ : G) (ρ : Representation ℂ G V) :
    skewSpectrum f g₁ ρ = (skewRFactor f g₁ ρ).adjoint ∘ₗ normalizedFourierTransform f ρ := by
  have h := adjoint_normalizedFourierTransform_comp_of_im_eq_zero
    (fun g ↦ im_mul_eq_zero (hf g) (hf (g * g₁))) f ρ LinearMap.id
  simp only [LinearMap.comp_id] at h; rw [skewSpectrum_def, skewRFactor_def, h]
theorem reducedSkewSpectrum_eq_adjoint_comp_of_im_eq_zero {f : G → ℂ}
    (hf : ∀ g : G, (f g).im = 0) (g₁ : G) (ρ : Representation ℂ G V)
    (H : Subgroup G) [Fintype H] : reducedSkewSpectrum f g₁ ρ H =
      (skewRFactor f g₁ ρ ∘ₗ subgroupTrivialProjector ρ H).adjoint ∘ₗ
        normalizedFourierTransform f ρ := by
  rw [reducedSkewSpectrum_def, skewRFactor_def,
    adjoint_normalizedFourierTransform_comp_of_im_eq_zero
      (fun g ↦ im_mul_eq_zero (hf g) (hf (g * g₁))) f ρ (subgroupTrivialProjector ρ H)]
section MultiOrbitSkew
variable (d : ℕ) (f : G → Fin d → ℂ) (g₁ : G) (ρ : Representation ℂ G V)
/-- Multi-orbit Skew Spectrum literal double sum for $I : \mathrm{Fin}\,3 \to \mathrm{Fin}\,d$. -/
noncomputable def multiOrbitSkewSpectrumSum (I : Fin 3 → Fin d) : V →ₗ[ℂ] V :=
  ((Fintype.card G : ℂ) ^ 2)⁻¹ •
    ∑ g : G, ∑ g₂ : G, (f g (I 0) * f (g * g₁) (I 1) * f g₂ (I 2)) • ((ρ g).adjoint ∘ₗ ρ g₂)
theorem multiOrbitSkewSpectrumSum_def (I : Fin 3 → Fin d) :
    multiOrbitSkewSpectrumSum d f g₁ ρ I = ((Fintype.card G : ℂ) ^ 2)⁻¹ •
      ∑ g : G, ∑ g₂ : G, (f g (I 0) * f (g * g₁) (I 1) * f g₂ (I 2)) • ((ρ g).adjoint ∘ₗ ρ g₂) :=
  (rfl)
@[simp, grind =] theorem multiOrbitSkewSpectrumSum_apply (I : Fin 3 → Fin d) (v : V) :
    multiOrbitSkewSpectrumSum d f g₁ ρ I v = ((Fintype.card G : ℂ) ^ 2)⁻¹ •
      ∑ g : G, ∑ g₂ : G, (f g (I 0) * f (g * g₁) (I 1) * f g₂ (I 2)) •
        (ρ g).adjoint (ρ g₂ v) := by simp [multiOrbitSkewSpectrumSum_def, LinearMap.sum_apply]
/-- Multi-orbit Skew Spectrum operator $\widehat{r}_{(I_0, I_1)}^\dagger \widehat{f}_{I_2}$. -/
noncomputable def multiOrbitSkewSpectrum (I : Fin 3 → Fin d) : V →ₗ[ℂ] V :=
  (normalizedFourierTransform (fun g ↦ f g (I 0) * f (g * g₁) (I 1)) ρ).adjoint ∘ₗ
    normalizedFourierTransform (fun g ↦ f g (I 2)) ρ
theorem multiOrbitSkewSpectrum_def (I : Fin 3 → Fin d) : multiOrbitSkewSpectrum d f g₁ ρ I =
    (normalizedFourierTransform (fun g ↦ f g (I 0) * f (g * g₁) (I 1)) ρ).adjoint ∘ₗ
      normalizedFourierTransform (fun g ↦ f g (I 2)) ρ := (rfl)
@[simp, grind =] theorem multiOrbitSkewSpectrum_apply (I : Fin 3 → Fin d) (v : V) :
    multiOrbitSkewSpectrum d f g₁ ρ I v =
      (normalizedFourierTransform (fun g ↦ f g (I 0) * f (g * g₁) (I 1)) ρ).adjoint
        (normalizedFourierTransform (fun g ↦ f g (I 2)) ρ v) := (rfl)
/-- Subgroup-reduced Multi-Orbit Skew Spectrum operator. -/
noncomputable def reducedMultiOrbitSkewSpectrum (H : Subgroup G) [Fintype H]
    (I : Fin 3 → Fin d) : V →ₗ[ℂ] V :=
  (normalizedFourierTransform (fun g ↦ f g (I 0) * f (g * g₁) (I 1)) ρ ∘ₗ
      subgroupTrivialProjector ρ H).adjoint ∘ₗ normalizedFourierTransform (fun g ↦ f g (I 2)) ρ
theorem reducedMultiOrbitSkewSpectrum_def (H : Subgroup G) [Fintype H] (I : Fin 3 → Fin d) :
    reducedMultiOrbitSkewSpectrum d f g₁ ρ H I =
      (normalizedFourierTransform (fun g ↦ f g (I 0) * f (g * g₁) (I 1)) ρ ∘ₗ
          subgroupTrivialProjector ρ H).adjoint ∘ₗ
        normalizedFourierTransform (fun g ↦ f g (I 2)) ρ := (rfl)
@[simp, grind =] theorem reducedMultiOrbitSkewSpectrum_apply (H : Subgroup G) [Fintype H]
    (I : Fin 3 → Fin d) (v : V) : reducedMultiOrbitSkewSpectrum d f g₁ ρ H I v =
      (normalizedFourierTransform (fun g ↦ f g (I 0) * f (g * g₁) (I 1)) ρ ∘ₗ
          subgroupTrivialProjector ρ H).adjoint
        (normalizedFourierTransform (fun g ↦ f g (I 2)) ρ v) := (rfl)
theorem reducedMultiOrbitSkewSpectrum_eq_subgroupTrivialProjector_comp
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H]
    (I : Fin 3 → Fin d) : reducedMultiOrbitSkewSpectrum d f g₁ ρ H I =
      subgroupTrivialProjector ρ H ∘ₗ multiOrbitSkewSpectrum d f g₁ ρ I := by
  rw [reducedMultiOrbitSkewSpectrum_def, LinearMap.adjoint_comp,
    adjoint_subgroupTrivialProjector ρ H hunit, LinearMap.comp_assoc, multiOrbitSkewSpectrum_def]
end MultiOrbitSkew
theorem multiOrbitSkewSpectrum_eq_sum_of_im_eq_zero (d : ℕ) {f : G → Fin d → ℂ}
    (hf : ∀ g i, (f g i).im = 0) (g₁ : G) (ρ : Representation ℂ G V) (I : Fin 3 → Fin d) :
    multiOrbitSkewSpectrum d f g₁ ρ I = multiOrbitSkewSpectrumSum d f g₁ ρ I := by
  have h := adjoint_normalizedFourierTransform_comp_of_im_eq_zero
    (fun g ↦ im_mul_eq_zero (hf g (I 0)) (hf (g * g₁) (I 1))) (fun g ↦ f g (I 2)) ρ LinearMap.id
  simp only [LinearMap.comp_id] at h
  rw [multiOrbitSkewSpectrum_def, multiOrbitSkewSpectrumSum_def, h]
end SkewSpectra

/-! ### Part 3: $k$-Correlation, $k$-Spectrum, and Fourier Bijection -/
section KCorrelations
variable {G : Type*} [Group G] [Fintype G]
section KCorr1
variable (k d : ℕ) (hk : 1 ≤ k) (f : G → Fin d → ℂ) (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d)
/-- Multi-orbit $k$-correlation ($k \ge 1$) of $f : G \to \mathrm{Fin}\,d \to \mathbb{C}$. -/
noncomputable def kCorrelation : ℂ := (Fintype.card G : ℂ)⁻¹ *
  ∑ g : G, f g (I ⟨0, hk⟩) * ∏ l : Fin (k - 1), f (g * Gtuple l) (I ⟨l.1 + 1, by omega⟩)
theorem kCorrelation_def : kCorrelation k d hk f Gtuple I = (Fintype.card G : ℂ)⁻¹ *
    ∑ g : G, f g (I ⟨0, hk⟩) * ∏ l : Fin (k - 1), f (g * Gtuple l) (I ⟨l.1 + 1, by omega⟩) :=
  (rfl)
end KCorr1
section KCorr2
variable (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ) (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d)
/-- Hermitian $k$-correlation ($k \ge 2$) conjugating the first $k - 1$ factors. -/
noncomputable def hermitianKCorrelation : ℂ := (Fintype.card G : ℂ)⁻¹ * ∑ g : G,
  star (f g (I ⟨k - 2, by omega⟩) *
      ∏ l : Fin (k - 2), f (g * Gtuple ⟨l.1, by omega⟩) (I ⟨l.1, by omega⟩)) *
    f (g * Gtuple ⟨k - 2, by omega⟩) (I ⟨k - 1, by omega⟩)
theorem hermitianKCorrelation_def :
    hermitianKCorrelation k d hk f Gtuple I = (Fintype.card G : ℂ)⁻¹ * ∑ g : G,
      star (f g (I ⟨k - 2, by omega⟩) *
          ∏ l : Fin (k - 2), f (g * Gtuple ⟨l.1, by omega⟩) (I ⟨l.1, by omega⟩)) *
        f (g * Gtuple ⟨k - 2, by omega⟩) (I ⟨k - 1, by omega⟩) := (rfl)
end KCorr2
theorem hermitianKCorrelation_eq_kCorrelation_of_im_eq_zero (k d : ℕ) (hk : 2 ≤ k)
    {f : G → Fin d → ℂ} (hf : ∀ g i, (f g i).im = 0)
    (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d) :
    hermitianKCorrelation k d hk f Gtuple I = kCorrelation k d (by omega) f Gtuple
      (fun m ↦ if m.1 = 0 then I ⟨k - 2, by omega⟩
        else if m.1 ≤ k - 2 then I ⟨m.1 - 1, by omega⟩ else I ⟨k - 1, by omega⟩) := by
  have hstar : ∀ x i, star (f x i) = f x i := fun x i ↦ Complex.conj_eq_iff_im.mpr (hf x i)
  rw [hermitianKCorrelation_def, kCorrelation_def]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [star_mul, star_prod, hstar]; rw [mul_comm (∏ _ : Fin (k - 2), _), mul_assoc]; congr 1
  let eFin : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr (by omega)
  let term : Fin (k - 1) → ℂ := fun l ↦ f (g * Gtuple l)
    ((fun m : Fin k ↦ if m.1 = 0 then I ⟨k - 2, by omega⟩
      else if m.1 ≤ k - 2 then I ⟨m.1 - 1, by omega⟩ else I ⟨k - 1, by omega⟩)
      ⟨l.1 + 1, by omega⟩)
  change _ = ∏ l : Fin (k - 1), term l
  rw [← Fintype.prod_equiv eFin (fun l ↦ term (eFin l)) term (fun _ ↦ rfl),
    Fin.prod_univ_castSucc]
  refine congrArg₂ _ (Finset.prod_congr rfl fun l _ ↦ ?_) ?_
  · dsimp only [term]
    rw [show eFin l.castSucc = ⟨l.1, by omega⟩ from Fin.ext (by simp [eFin])]
    simp [show l.1 + 1 ≤ k - 2 by omega]
  · dsimp only [term]; simp only [show ¬ ((eFin (Fin.last (k - 2))).1 + 1 = 0) by simp [eFin],
      show ¬ ((eFin (Fin.last (k - 2))).1 + 1 ≤ k - 2) by simp [eFin], ↓reduceIte]
    exact congrArg (fun x ↦ f (g * x) (I ⟨k - 1, by omega⟩))
      (congrArg Gtuple (Fin.ext (by simp [eFin])))
end KCorrelations

section KSpectrumRFactors
variable {G : Type*} [Group G] (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ)
  (Gtuple : Fin (k - 2) → G)
/-- Auxiliary product function $r^{(k)}_J(G_{k-2}, g)$ for $k \ge 2$. -/
def kSpectrumRFun (J : Fin (k - 1) → Fin d) (g : G) : ℂ :=
  f g (J ⟨k - 2, by omega⟩) * ∏ l : Fin (k - 2), f (g * Gtuple l) (J ⟨l.1, by omega⟩)
theorem kSpectrumRFun_def (J : Fin (k - 1) → Fin d) : kSpectrumRFun k d hk f Gtuple J = fun g ↦
    f g (J ⟨k - 2, by omega⟩) * ∏ l : Fin (k - 2), f (g * Gtuple l) (J ⟨l.1, by omega⟩) := (rfl)
@[simp, grind =] theorem kSpectrumRFun_apply (J : Fin (k - 1) → Fin d) (g : G) :
    kSpectrumRFun k d hk f Gtuple J g =
      f g (J ⟨k - 2, by omega⟩) * ∏ l : Fin (k - 2), f (g * Gtuple l) (J ⟨l.1, by omega⟩) := (rfl)
variable {V : Type*} [Fintype G] [AddCommGroup V] [Module ℂ V]
/-- Normalized Fourier factor $\widehat{r}^{(k)}_J(G_{k-2}, \rho)$ of the $k$-Spectrum. -/
noncomputable def kSpectrumRFactor (J : Fin (k - 1) → Fin d) (ρ : Representation ℂ G V) :
    V →ₗ[ℂ] V := normalizedFourierTransform (kSpectrumRFun k d hk f Gtuple J) ρ
theorem kSpectrumRFactor_def (J : Fin (k - 1) → Fin d) (ρ : Representation ℂ G V) :
    kSpectrumRFactor k d hk f Gtuple J ρ =
      normalizedFourierTransform (kSpectrumRFun k d hk f Gtuple J) ρ := (rfl)
@[simp, grind =] theorem kSpectrumRFactor_apply (J : Fin (k - 1) → Fin d)
    (ρ : Representation ℂ G V) (v : V) : kSpectrumRFactor k d hk f Gtuple J ρ v =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, kSpectrumRFun k d hk f Gtuple J g • ρ g v := by
  simp [kSpectrumRFactor_def]
/-- Subgroup-reduced $r$-factor $\widehat{r}^{(k)}_J(G_{k-2}, \rho) \circ \tau_H(\rho)$. -/
noncomputable def reducedKSpectrumRFactor (J : Fin (k - 1) → Fin d)
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] : V →ₗ[ℂ] V :=
  kSpectrumRFactor k d hk f Gtuple J ρ ∘ₗ subgroupTrivialProjector ρ H
theorem reducedKSpectrumRFactor_def (J : Fin (k - 1) → Fin d) (ρ : Representation ℂ G V)
    (H : Subgroup G) [Fintype H] : reducedKSpectrumRFactor k d hk f Gtuple J ρ H =
      kSpectrumRFactor k d hk f Gtuple J ρ ∘ₗ subgroupTrivialProjector ρ H := (rfl)
@[simp, grind =] theorem reducedKSpectrumRFactor_apply (J : Fin (k - 1) → Fin d)
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (v : V) :
    reducedKSpectrumRFactor k d hk f Gtuple J ρ H v =
      kSpectrumRFactor k d hk f Gtuple J ρ (subgroupTrivialProjector ρ H v) := (rfl)
end KSpectrumRFactors

section KSpectra
variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
section KSpectrumDefs
variable (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ) (Gtuple : Fin (k - 2) → G)
/-- Multi-orbit $k$-Spectrum operator ($k \ge 2$). -/
noncomputable def kSpectrum (ρ : Representation ℂ G V) (I : Fin k → Fin d) : V →ₗ[ℂ] V :=
  (kSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) ρ).adjoint ∘ₗ
    normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩)) ρ
theorem kSpectrum_def (ρ : Representation ℂ G V) (I : Fin k → Fin d) :
    kSpectrum k d hk f Gtuple ρ I =
      (kSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) ρ).adjoint ∘ₗ
        normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩)) ρ := (rfl)
@[simp, grind =] theorem kSpectrum_apply (ρ : Representation ℂ G V) (I : Fin k → Fin d) (v : V) :
    kSpectrum k d hk f Gtuple ρ I v =
      (kSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) ρ).adjoint
        (normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩)) ρ v) := (rfl)
/-- Subgroup-reduced Multi-Orbit $k$-Spectrum operator ($k \ge 2$). -/
noncomputable def reducedKSpectrum (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    (I : Fin k → Fin d) : V →ₗ[ℂ] V :=
  (reducedKSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) ρ H).adjoint ∘ₗ
    normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩)) ρ
theorem reducedKSpectrum_def (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    (I : Fin k → Fin d) : reducedKSpectrum k d hk f Gtuple ρ H I =
      (reducedKSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) ρ H).adjoint ∘ₗ
        normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩)) ρ := (rfl)
@[simp, grind =] theorem reducedKSpectrum_apply (ρ : Representation ℂ G V) (H : Subgroup G)
    [Fintype H] (I : Fin k → Fin d) (v : V) : reducedKSpectrum k d hk f Gtuple ρ H I v =
      (reducedKSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) ρ H).adjoint
        (normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩)) ρ v) := (rfl)
theorem reducedKSpectrum_eq_subgroupTrivialProjector_comp (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H]
    (I : Fin k → Fin d) : reducedKSpectrum k d hk f Gtuple ρ H I =
      subgroupTrivialProjector ρ H ∘ₗ kSpectrum k d hk f Gtuple ρ I := by
  rw [reducedKSpectrum_def, reducedKSpectrumRFactor_def, LinearMap.adjoint_comp,
    adjoint_subgroupTrivialProjector ρ H hunit, LinearMap.comp_assoc, kSpectrum_def]
end KSpectrumDefs
omit [Fintype G] in
private lemma kSpectrumRFun_three_eq (d : ℕ) (f : G → Fin d → ℂ) (Gtuple : Fin 1 → G)
    (I : Fin 3 → Fin d) : kSpectrumRFun 3 d (by decide) f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) =
      (fun g ↦ f g ((I ∘ swap 0 1) 0) * f (g * Gtuple 0) ((I ∘ swap 0 1) 1)) ∧
    (fun g ↦ f g (I ⟨3 - 1, by omega⟩)) = fun g ↦ f g ((I ∘ swap 0 1) 2) := by
  have h : swap (0 : Fin 3) 1 0 = 1 ∧ swap (0 : Fin 3) 1 1 = 0 ∧ swap (0 : Fin 3) 1 2 = 2 := by
    decide
  exact ⟨funext fun g ↦ by simp [kSpectrumRFun_apply, h], funext fun g ↦ by simp [h]⟩
section ThreeEq
variable (d : ℕ) (f : G → Fin d → ℂ) (Gtuple : Fin 1 → G) (ρ : Representation ℂ G V)
theorem kSpectrum_three_eq_multiOrbitSkewSpectrum (I : Fin 3 → Fin d) :
    kSpectrum 3 d (by decide) f Gtuple ρ I =
      multiOrbitSkewSpectrum d f (Gtuple 0) ρ (I ∘ swap 0 1) := by
  obtain ⟨hr, hf3⟩ := kSpectrumRFun_three_eq d f Gtuple I
  rw [kSpectrum_def, kSpectrumRFactor_def, multiOrbitSkewSpectrum_def, hr, hf3]
theorem reducedKSpectrum_three_eq_reducedMultiOrbitSkewSpectrum (H : Subgroup G) [Fintype H]
    (I : Fin 3 → Fin d) : reducedKSpectrum 3 d (by decide) f Gtuple ρ H I =
      reducedMultiOrbitSkewSpectrum d f (Gtuple 0) ρ H (I ∘ swap 0 1) := by
  obtain ⟨hr, hf3⟩ := kSpectrumRFun_three_eq d f Gtuple I
  rw [reducedKSpectrum_def, reducedKSpectrumRFactor_def, kSpectrumRFactor_def,
    reducedMultiOrbitSkewSpectrum_def, hr, hf3]
end ThreeEq
theorem kSpectrum_three_one_eq_skewSpectrum_of_im_eq_zero {f : G → ℂ} (hf : ∀ g, (f g).im = 0)
    (g₁ : G) (ρ : Representation ℂ G V) : kSpectrum 3 1 (by decide) (fun g _ ↦ f g)
      (fun _ ↦ g₁) ρ (fun _ ↦ 0) = skewSpectrum f g₁ ρ := by
  rw [kSpectrum_three_eq_multiOrbitSkewSpectrum,
    skewSpectrum_eq_adjoint_skewRFactor_comp_of_im_eq_zero hf, multiOrbitSkewSpectrum_def,
    skewRFactor_def]
theorem reducedKSpectrum_three_one_eq_reducedSkewSpectrum_of_im_eq_zero {f : G → ℂ}
    (hf : ∀ g, (f g).im = 0) (g₁ : G) (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] :
    reducedKSpectrum 3 1 (by decide) (fun g _ ↦ f g) (fun _ ↦ g₁) ρ H (fun _ ↦ 0) =
      reducedSkewSpectrum f g₁ ρ H := by
  rw [reducedKSpectrum_three_eq_reducedMultiOrbitSkewSpectrum,
    reducedSkewSpectrum_eq_adjoint_comp_of_im_eq_zero hf, reducedMultiOrbitSkewSpectrum_def,
    skewRFactor_def]
private lemma normalizedFourierTransform_adjoint_apply_unitary (h : G → ℂ)
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (u : V) :
    (normalizedFourierTransform h ρ).adjoint u =
      (Fintype.card G : ℂ)⁻¹ • ∑ g : G, star (h g) • ρ g⁻¹ u := by
  rw [← normalizedFourierTransform_star_inv_eq_adjoint ρ hunit h,
    normalizedFourierTransform_apply]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv G) (fun g : G ↦ star (h g⁻¹) • ρ g u)
    (fun g : G ↦ star (h g) • ρ g⁻¹ u) fun g ↦ by simp)
/-- In any unitary representation, `kSpectrum` is the normalized Fourier transform of
`hermitianKCorrelation` in its last group argument. -/
theorem kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation
    (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ) (Gtuple : Fin (k - 2) → G)
    (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (I : Fin k → Fin d) : kSpectrum k d hk f Gtuple ρ I = normalizedFourierTransform
      (fun s ↦ hermitianKCorrelation k d hk f (Fin.snoc Gtuple s ∘ finCongr (by omega)) I) ρ := by
  ext v; set ec : Fin (k - 1) ≃ Fin ((k - 2) + 1) := finCongr (by omega)
  rw [kSpectrum_def, LinearMap.comp_apply, kSpectrumRFactor_def,
    normalizedFourierTransform_adjoint_apply_unitary _ ρ hunit,
    normalizedFourierTransform_apply, normalizedFourierTransform_apply]
  simp only [map_smul, map_sum, Finset.smul_sum]
  simp_rw [hermitianKCorrelation_def, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  congr 1; ext g; refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun s ↦ ?_).symm
  have hrep : ρ g⁻¹ (ρ (g * s) v) = ρ s v := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]
  simp only [Equiv.coe_mulLeft, kSpectrumRFun_apply, Function.comp_apply]; rw [hrep]
  have hlast : (Fin.snoc Gtuple s : Fin ((k - 2) + 1) → G) (ec ⟨k - 2, by omega⟩) = s := by
    rw [show ec ⟨k - 2, by omega⟩ = Fin.last (k - 2) from Fin.ext (by simp [ec]), Fin.snoc_last]
  have hinit : (∏ l : Fin (k - 2), f (g * (Fin.snoc Gtuple s : Fin ((k - 2) + 1) → G)
      (ec ⟨l.1, by omega⟩)) (I ⟨l.1, by omega⟩)) =
      ∏ l : Fin (k - 2), f (g * Gtuple l) (I ⟨l.1, by omega⟩) :=
    Finset.prod_congr rfl fun l _ ↦ by
      rw [show ec ⟨l.1, by omega⟩ = l.castSucc from Fin.ext (by simp [ec]), Fin.snoc_castSucc]
  rw [hlast, hinit, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
end KSpectra
private def corrIndexEquiv (k : ℕ) (hk : 2 ≤ k) : Fin k ≃ Fin k where
  toFun m := if m.1 = 0 then ⟨k - 2, by omega⟩
    else if m.1 ≤ k - 2 then ⟨m.1 - 1, by omega⟩ else ⟨k - 1, by omega⟩
  invFun j := if _hj : j.1 < k - 2 then ⟨j.1 + 1, by omega⟩
    else if j.1 = k - 2 then ⟨0, Nat.zero_lt_of_lt hk⟩ else ⟨k - 1, by have := hk; omega⟩
  left_inv m := Fin.ext <| by
    if h0 : m.1 = 0 then simp [h0]
    else if hle : m.1 ≤ k - 2 then
      simp [h0, hle, show m.1 - 1 < k - 2 by omega, show m.1 - 1 + 1 = m.1 by omega]
    else simp [show m.1 = k - 1 by omega, show ¬ (k - 1 = 0) by omega,
      show ¬ (k - 1 ≤ k - 2) by omega, show ¬ (k - 1 < k - 2) by omega,
      show ¬ (k - 1 = k - 2) by omega]
  right_inv j := Fin.ext <| by
    if hlt : j.1 < k - 2 then simp [hlt, show j.1 + 1 ≤ k - 2 by omega]
    else if heq : j.1 = k - 2 then simp [heq]
    else simp [show j.1 = k - 1 by omega, show ¬ (k - 1 < k - 2) by omega,
      show ¬ (k - 1 = k - 2) by omega, show ¬ (k - 1 = 0) by omega,
      show ¬ (k - 1 ≤ k - 2) by omega]
section FourierBijection
variable {G ι : Type*} [Group G] [Fintype G] [Finite ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)]
/-- Over a complete family of unitary irreps, $k$-Spectrum equality equals Hermitian correlation
equality. -/
theorem kSpectrum_eq_iff_hermitianKCorrelation_eq
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (k d : ℕ) (hk : 2 ≤ k) (f₁ f₂ : G → Fin d → ℂ) :
    (∀ (i : ι) (Gtuple : Fin (k - 2) → G) (I : Fin k → Fin d),
      kSpectrum k d hk f₁ Gtuple (ρ i) I = kSpectrum k d hk f₂ Gtuple (ρ i) I) ↔
      (∀ (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d),
        hermitianKCorrelation k d hk f₁ Gtuple I = hermitianKCorrelation k d hk f₂ Gtuple I) := by
  let _ : Fintype ι := Fintype.ofFinite ι; constructor
  · intro hspec Gtuple I
    let Ginit : Fin (k - 2) → G := fun l ↦ Gtuple ⟨l.1, by omega⟩
    let s₀ : G := Gtuple ⟨k - 2, by omega⟩
    let c (f : G → Fin d → ℂ) (s : G) :=
      hermitianKCorrelation k d hk f (Fin.snoc Ginit s ∘ finCongr (by omega)) I
    have hsnoc : Fin.snoc Ginit s₀ ∘ finCongr (by omega : k - 1 = (k - 2) + 1) = Gtuple := by
      ext l; simp only [Function.comp_apply]; by_cases hl : l.1 < k - 2
      · rw [show finCongr (by omega : k - 1 = (k - 2) + 1) l =
          (⟨l.1, hl⟩ : Fin (k - 2)).castSucc from Fin.ext (by simp), Fin.snoc_castSucc]
      · have hl_eq : l.1 = k - 2 := by omega
        rw [show finCongr (by omega : k - 1 = (k - 2) + 1) l = Fin.last (k - 2) from
          Fin.ext (by simp [hl_eq]), Fin.snoc_last]; exact congrArg Gtuple (Fin.ext hl_eq.symm)
    rw [← hsnoc]; change c f₁ s₀ = c f₂ s₀
    rw [normalizedFourier_inversion ρ hind hcard (c f₁) s₀,
      normalizedFourier_inversion ρ hind hcard (c f₂) s₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation k d hk f₁ Ginit (ρ i)
        (hunit i) I,
      ← kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation k d hk f₂ Ginit (ρ i)
        (hunit i) I, hspec i Ginit I]
  · intro hcorr i Gtuple I
    rw [kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation k d hk f₁ Gtuple (ρ i)
        (hunit i) I,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation k d hk f₂ Gtuple (ρ i)
        (hunit i) I]
    exact congrArg (normalizedFourierTransform · (ρ i)) (funext fun s ↦ hcorr _ I)
theorem kSpectrum_eq_iff_kCorrelation_eq_of_im_eq_zero
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : G → Fin d → ℂ}
    (hf₁ : ∀ g i, (f₁ g i).im = 0) (hf₂ : ∀ g i, (f₂ g i).im = 0) :
    (∀ (i : ι) (Gtuple : Fin (k - 2) → G) (I : Fin k → Fin d),
      kSpectrum k d hk f₁ Gtuple (ρ i) I = kSpectrum k d hk f₂ Gtuple (ρ i) I) ↔
      (∀ (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d),
        kCorrelation k d (by omega) f₁ Gtuple I = kCorrelation k d (by omega) f₂ Gtuple I) := by
  rw [kSpectrum_eq_iff_hermitianKCorrelation_eq ρ hind hcard hunit k d hk f₁ f₂]
  simp_rw [hermitianKCorrelation_eq_kCorrelation_of_im_eq_zero k d hk hf₁,
    hermitianKCorrelation_eq_kCorrelation_of_im_eq_zero k d hk hf₂]
  have heq : ∀ I : Fin k → Fin d, (fun m : Fin k ↦ if m.1 = 0 then I ⟨k - 2, by omega⟩
      else if m.1 ≤ k - 2 then I ⟨m.1 - 1, by omega⟩ else I ⟨k - 1, by omega⟩) =
      I ∘ corrIndexEquiv k hk := fun I ↦ by funext m; dsimp [corrIndexEquiv]; split_ifs <;> rfl
  simp_rw [heq]; exact ⟨fun h Gtuple J ↦ by
      simpa [Function.comp_assoc, (corrIndexEquiv k hk).symm_comp_self] using
        h Gtuple (J ∘ (corrIndexEquiv k hk).symm),
    fun h Gtuple I ↦ h Gtuple (I ∘ corrIndexEquiv k hk)⟩
end FourierBijection
private lemma natCard_partition_eq (n : ℕ) :
    Nat.card n.Partition = Nat.card (ConjClasses (Perm (Fin n))) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, TauCeti.card_conjClasses_perm]
theorem kSpectrum_spechtUnitaryRep_eq_iff_hermitianKCorrelation_eq {n : ℕ}
    (k d : ℕ) (hk : 2 ≤ k) (f₁ f₂ : Perm (Fin n) → Fin d → ℂ) :
    (∀ (lam : n.Partition) (Gtuple : Fin (k - 2) → Perm (Fin n)) (I : Fin k → Fin d),
      kSpectrum k d hk f₁ Gtuple lam.spechtUnitaryRep I =
        kSpectrum k d hk f₂ Gtuple lam.spechtUnitaryRep I) ↔
      (∀ (Gtuple : Fin (k - 1) → Perm (Fin n)) (I : Fin k → Fin d),
        hermitianKCorrelation k d hk f₁ Gtuple I = hermitianKCorrelation k d hk f₂ Gtuple I) :=
  kSpectrum_eq_iff_hermitianKCorrelation_eq (fun lam : n.Partition ↦ lam.spechtUnitaryRep)
    (Nat.Partition.pairwise_isEmpty_equiv_spechtUnitaryRep n) (natCard_partition_eq n)
    (fun lam ↦ Nat.Partition.spechtUnitaryRep_isUnitary lam) k d hk f₁ f₂
/-- Fourier bijection on $S_n$ for real signals over `lam.spechtUnitaryRep`. -/
theorem kSpectrum_spechtUnitaryRep_eq_iff_kCorrelation_eq_of_im_eq_zero {n : ℕ}
    (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : Perm (Fin n) → Fin d → ℂ}
    (hf₁ : ∀ g i, (f₁ g i).im = 0) (hf₂ : ∀ g i, (f₂ g i).im = 0) :
    (∀ (lam : n.Partition) (Gtuple : Fin (k - 2) → Perm (Fin n)) (I : Fin k → Fin d),
      kSpectrum k d hk f₁ Gtuple lam.spechtUnitaryRep I =
        kSpectrum k d hk f₂ Gtuple lam.spechtUnitaryRep I) ↔
      (∀ (Gtuple : Fin (k - 1) → Perm (Fin n)) (I : Fin k → Fin d),
        kCorrelation k d (by omega) f₁ Gtuple I = kCorrelation k d (by omega) f₂ Gtuple I) :=
  kSpectrum_eq_iff_kCorrelation_eq_of_im_eq_zero (fun lam : n.Partition ↦ lam.spechtUnitaryRep)
    (Nat.Partition.pairwise_isEmpty_equiv_spechtUnitaryRep n) (natCard_partition_eq n)
    (fun lam ↦ Nat.Partition.spechtUnitaryRep_isUnitary lam) k d hk hf₁ hf₂

/-! ### Part 4: Left-Translation Invariance and Errata Counterexample -/
section LeftTranslateInvariance
variable {G V : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
theorem kCorrelation_leftTranslate (k d : ℕ) (hk : 1 ≤ k) {f₁ f₂ : G → Fin d → ℂ} (σ : G)
    (hf : ∀ g i, f₁ g i = f₂ (σ * g) i) (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d) :
    kCorrelation k d hk f₁ Gtuple I = kCorrelation k d hk f₂ Gtuple I := by
  rw [kCorrelation_def, kCorrelation_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g ↦ by
    simp only [Equiv.coe_mulLeft, hf, mul_assoc]
theorem hermitianKCorrelation_leftTranslate (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : G → Fin d → ℂ} (σ : G)
    (hf : ∀ g i, f₁ g i = f₂ (σ * g) i) (Gtuple : Fin (k - 1) → G) (I : Fin k → Fin d) :
    hermitianKCorrelation k d hk f₁ Gtuple I = hermitianKCorrelation k d hk f₂ Gtuple I := by
  rw [hermitianKCorrelation_def, hermitianKCorrelation_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g ↦ by
    simp only [Equiv.coe_mulLeft, hf, mul_assoc]
theorem kSpectrum_leftTranslate (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : G → Fin d → ℂ} (σ : G)
    (hf : ∀ g i, f₁ g i = f₂ (σ * g) i) (Gtuple : Fin (k - 2) → G) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (I : Fin k → Fin d) :
    kSpectrum k d hk f₁ Gtuple ρ I = kSpectrum k d hk f₂ Gtuple ρ I := by
  rw [kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation k d hk f₁ Gtuple ρ hunit I,
    kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation k d hk f₂ Gtuple ρ hunit I]
  exact congrArg (normalizedFourierTransform · ρ)
    (funext fun s ↦ hermitianKCorrelation_leftTranslate k d hk σ hf _ I)
theorem reducedKSpectrum_leftTranslate (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : G → Fin d → ℂ} (σ : G)
    (hf : ∀ g i, f₁ g i = f₂ (σ * g) i) (Gtuple : Fin (k - 2) → G) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H]
    (I : Fin k → Fin d) : reducedKSpectrum k d hk f₁ Gtuple ρ H I =
      reducedKSpectrum k d hk f₂ Gtuple ρ H I := by
  rw [reducedKSpectrum_eq_subgroupTrivialProjector_comp k d hk f₁ Gtuple ρ hunit H I,
    reducedKSpectrum_eq_subgroupTrivialProjector_comp k d hk f₂ Gtuple ρ hunit H I,
    kSpectrum_leftTranslate k d hk σ hf Gtuple ρ hunit I]
omit [Fintype G] in
private lemma adjoint_rep_eq_inv (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (g : G) : (ρ g).adjoint = ρ g⁻¹ := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; intro u v; have h := hunit g (ρ g⁻¹ u) v
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact h.symm
theorem skewSpectrum_leftTranslate {f₁ f₂ : G → ℂ} (σ : G) (hf : ∀ g : G, f₁ g = f₂ (σ * g))
    (g₁ : G) (ρ : Representation ℂ G V) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) :
    skewSpectrum f₁ g₁ ρ = skewSpectrum f₂ g₁ ρ := by
  rw [skewSpectrum_def, skewSpectrum_def]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g ↦
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g₂ ↦ ?_
  simp only [Equiv.coe_mulLeft, hf, mul_assoc]
  rw [adjoint_rep_eq_inv ρ hunit g, adjoint_rep_eq_inv ρ hunit (σ * g),
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]
theorem reducedSkewSpectrum_leftTranslate {f₁ f₂ : G → ℂ} (σ : G)
    (hf : ∀ g : G, f₁ g = f₂ (σ * g)) (g₁ : G) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H] :
    reducedSkewSpectrum f₁ g₁ ρ H = reducedSkewSpectrum f₂ g₁ ρ H := by
  rw [reducedSkewSpectrum_eq_subgroupTrivialProjector_comp f₁ g₁ ρ hunit H,
    reducedSkewSpectrum_eq_subgroupTrivialProjector_comp f₂ g₁ ρ hunit H,
    skewSpectrum_leftTranslate σ hf g₁ ρ hunit]
theorem multiOrbitSkewSpectrum_leftTranslate (d : ℕ) {f₁ f₂ : G → Fin d → ℂ} (σ : G)
    (hf : ∀ g i, f₁ g i = f₂ (σ * g) i) (g₁ : G) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (I : Fin 3 → Fin d) :
    multiOrbitSkewSpectrum d f₁ g₁ ρ I = multiOrbitSkewSpectrum d f₂ g₁ ρ I := by
  have hswap : I = (I ∘ swap 0 1) ∘ swap 0 1 := funext fun j ↦ by simp
  rw [hswap, ← kSpectrum_three_eq_multiOrbitSkewSpectrum d f₁ (fun _ ↦ g₁) ρ (I ∘ swap 0 1),
    ← kSpectrum_three_eq_multiOrbitSkewSpectrum d f₂ (fun _ ↦ g₁) ρ (I ∘ swap 0 1)]
  exact kSpectrum_leftTranslate 3 d (by decide) σ hf (fun _ ↦ g₁) ρ hunit _
theorem reducedMultiOrbitSkewSpectrum_leftTranslate (d : ℕ) {f₁ f₂ : G → Fin d → ℂ} (σ : G)
    (hf : ∀ g i, f₁ g i = f₂ (σ * g) i) (g₁ : G) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H]
    (I : Fin 3 → Fin d) : reducedMultiOrbitSkewSpectrum d f₁ g₁ ρ H I =
      reducedMultiOrbitSkewSpectrum d f₂ g₁ ρ H I := by
  rw [reducedMultiOrbitSkewSpectrum_eq_subgroupTrivialProjector_comp d f₁ g₁ ρ hunit H I,
    reducedMultiOrbitSkewSpectrum_eq_subgroupTrivialProjector_comp d f₂ g₁ ρ hunit H I,
    multiOrbitSkewSpectrum_leftTranslate d σ hf g₁ ρ hunit I]
private lemma unreversedReducedSkewSpectrum_one_eq_ft (f : G → ℂ) (ρ : Representation ℂ G V)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (H : Subgroup G) [Fintype H] :
    unreversedReducedSkewSpectrum f 1 ρ H = normalizedFourierTransform
      (fun t ↦ ((Fintype.card G : ℂ) * Fintype.card H)⁻¹ *
        ∑ g : G, ∑ h : H, f g * f (g * 1) * f (h.1⁻¹ * g * t)) ρ := by
  ext v; rw [unreversedReducedSkewSpectrum_apply, normalizedFourierTransform_apply]
  simp only [adjoint_subgroupTrivialProjector ρ H hunit, adjoint_rep_eq_inv ρ hunit,
    subgroupTrivialProjector_apply, map_smul, map_sum, Finset.smul_sum, Finset.mul_sum,
    Finset.sum_smul, smul_smul]
  have h1 (g : G) : (∑ g₂ : G, ∑ h : H, (((Fintype.card G : ℂ) ^ 2)⁻¹ *
      ((f g * f (g * 1) * f g₂) * (Fintype.card H : ℂ)⁻¹)) • ρ g⁻¹ (ρ h.1 (ρ g₂ v))) =
      ∑ t : G, ∑ h : H, ((Fintype.card G : ℂ)⁻¹ * (((Fintype.card G : ℂ) * Fintype.card H)⁻¹ *
        (f g * f (g * 1) * f (h.1⁻¹ * g * t)))) • ρ t v := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ (Fintype.sum_equiv (Equiv.mulLeft (h.1⁻¹ * g)) _ _
      fun t ↦ ?_).symm
    simp only [Equiv.coe_mulLeft, ← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel_left,
      inv_mul_cancel_left]; congr 1; rw [sq, mul_inv]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
end LeftTranslateInvariance
section PermInvariance
variable {n : ℕ} (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : Perm (Fin n) → Fin d → ℂ}
/-- Invariance of the Multi-Orbit $k$-Spectrum on $S_n$ under left translation. -/
theorem kSpectrum_eq_of_areLeftTranslateEquiv (h : AreLeftTranslateEquiv f₁ f₂)
    (lam : n.Partition) (Gtuple : Fin (k - 2) → Perm (Fin n)) (I : Fin k → Fin d) :
    kSpectrum k d hk f₁ Gtuple lam.spechtUnitaryRep I =
      kSpectrum k d hk f₂ Gtuple lam.spechtUnitaryRep I := by
  obtain ⟨σ, hσ⟩ := h; exact kSpectrum_leftTranslate k d hk σ (fun g i ↦ congrFun (hσ g) i) Gtuple
    lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I
theorem reducedKSpectrum_eq_of_areLeftTranslateEquiv (h : AreLeftTranslateEquiv f₁ f₂)
    (lam : n.Partition) (Gtuple : Fin (k - 2) → Perm (Fin n))
    (H : Subgroup (Perm (Fin n))) [Fintype H] (I : Fin k → Fin d) :
    reducedKSpectrum k d hk f₁ Gtuple lam.spechtUnitaryRep H I =
      reducedKSpectrum k d hk f₂ Gtuple lam.spechtUnitaryRep H I := by
  obtain ⟨σ, hσ⟩ := h; exact reducedKSpectrum_leftTranslate k d hk σ (fun g i ↦ congrFun (hσ g) i)
    Gtuple lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) H I
end PermInvariance
/-- Counterexample showing that the unreversed factor order fails $(\hat{r}\tau)^\dagger \hat{f}$
factorization and isomorphism invariance on 4-vertex loopless $\{0, 1\}$-graphs. -/
theorem exists_isomorphic_loopless_unreversedReducedSkewSpectrum_ne :
    ∃ (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ) (lam : (4 : ℕ).Partition),
      IsLoopless A₁ ∧ IsLoopless A₂ ∧ AreGraphIsomorphic A₁ A₂ ∧
        unreversedReducedSkewSpectrum (graphFunction (by decide) A₁) 1 lam.spechtUnitaryRep
            (Perm.finTwoLastStabilizer 4) ≠
          unreversedReducedSkewSpectrum (graphFunction (by decide) A₂) 1 lam.spechtUnitaryRep
            (Perm.finTwoLastStabilizer 4) ∧
        unreversedReducedSkewSpectrum (graphFunction (by decide) A₁) 1 lam.spechtUnitaryRep
            (Perm.finTwoLastStabilizer 4) ≠
          reducedSkewSpectrum (graphFunction (by decide) A₁) 1 lam.spechtUnitaryRep
            (Perm.finTwoLastStabilizer 4) := by
  classical
  let H := Perm.finTwoLastStabilizer 4; let σ₀ : Perm (Fin 4) := swap 1 2
  let A₂ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦ if j = 2 ∧ i = 3 then 1 else 0
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ := fun i j ↦ A₂ (σ₀ i) (σ₀ j)
  have hloop₂ : IsLoopless A₂ := fun i ↦ by fin_cases i <;> simp [A₂]
  let f₁ := graphFunction (by decide : 2 ≤ 4) A₁; let f₂ := graphFunction (by decide : 2 ≤ 4) A₂
  have hf₂_mem : ∀ g : Perm (Fin 4), f₂ g = if g ∈ H then 1 else 0 := fun g ↦ by
    simp only [f₂, A₂, H, Perm.mem_finTwoLastStabilizer_iff_of_two_le (n := 4) (by decide)]; rfl
  have hU₂_eq_R₂ (lam : (4 : ℕ).Partition) : unreversedReducedSkewSpectrum f₂ 1
      lam.spechtUnitaryRep H = reducedSkewSpectrum f₂ 1 lam.spechtUnitaryRep H :=
    LinearMap.ext fun v ↦ by
      let ρ := lam.spechtUnitaryRep; have hu := Nat.Partition.spechtUnitaryRep_isUnitary lam
      rw [unreversedReducedSkewSpectrum_apply, reducedSkewSpectrum_apply]; congr 1
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
      by_cases hg : g ∈ H
      · congr 1; rw [LinearMap.adjoint_comp, LinearMap.comp_apply,
          adjoint_subgroupTrivialProjector ρ H hu, adjoint_rep_eq_inv ρ hu g,
          subgroupTrivialProjector_apply, subgroupTrivialProjector_apply, map_smul, map_sum]
        congr 1; let g' : H := ⟨g⁻¹, H.inv_mem hg⟩
        exact (Fintype.sum_equiv (Equiv.mulLeft g') _ (fun h : H ↦ ρ h.1 (ρ g₂ v)) fun h ↦ by
            simp [g', ρ, map_mul]).trans
          (Fintype.sum_equiv (Equiv.mulRight g') _ (fun h : H ↦ ρ h.1 (ρ g₂ v)) fun h ↦ by
            simp [g', ρ, map_mul]).symm
      · simp [hf₂_mem g, hg]
  have hex : ∃ lam : (4 : ℕ).Partition,
      unreversedReducedSkewSpectrum f₁ 1 lam.spechtUnitaryRep H ≠
        unreversedReducedSkewSpectrum f₂ 1 lam.spechtUnitaryRep H := by
    by_contra hall; push Not at hall
    let K (f : Perm (Fin 4) → ℂ) (t : Perm (Fin 4)) : ℂ :=
      ((Fintype.card (Perm (Fin 4)) : ℂ) * Fintype.card H)⁻¹ *
        ∑ g : Perm (Fin 4), ∑ h : H, f g * f (g * 1) * f (h.1⁻¹ * g * t)
    have hinv := normalizedFourier_inversion (fun lam : (4 : ℕ).Partition ↦ lam.spechtUnitaryRep)
      (Nat.Partition.pairwise_isEmpty_equiv_spechtUnitaryRep 4) (natCard_partition_eq 4)
    have hKeq : K f₁ 1 = K f₂ 1 := by
      rw [hinv (K f₁) 1, hinv (K f₂) 1]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hu := Nat.Partition.spechtUnitaryRep_isUnitary lam
      rw [← unreversedReducedSkewSpectrum_one_eq_ft f₁ _ hu H,
        ← unreversedReducedSkewSpectrum_one_eq_ft f₂ _ hu H, hall lam]
    have hc0 : ((Fintype.card (Perm (Fin 4)) : ℂ) * Fintype.card H)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    have hsum := mul_left_cancel₀ hc0 hKeq
    have hs : swap (0 : Fin 4) 1 ∈ H := by
      rw [Perm.mem_finTwoLastStabilizer_iff_of_two_le (by decide)]; decide
    have hne : (1 : H) ≠ ⟨swap 0 1, hs⟩ := fun h ↦
      absurd (by simpa using congrArg (fun x : H ↦ x.1 0) h : (1 : Perm (Fin 4)) 0 = swap 0 1 0)
        (by decide)
    have huniv : (Finset.univ : Finset H) = {1, ⟨swap 0 1, hs⟩} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) <| by
        rw [Finset.card_pair hne, Finset.card_univ, Perm.card_finTwoLastStabilizer]; decide).symm
    let b₂ (g : Perm (Fin 4)) : Bool := (g 2 == 2) && (g 3 == 3)
    let b₁ (g : Perm (Fin 4)) : Bool := b₂ (σ₀ * g)
    have hb (b : Perm (Fin 4) → Bool) (f : Perm (Fin 4) → ℂ)
        (hf : ∀ g, f g = if b g then 1 else 0) :
        (∑ g : Perm (Fin 4), ∑ h : H, f g * f (g * 1) * f (h.1⁻¹ * g * 1)) =
          ((∑ g : Perm (Fin 4), ((if b g then 1 else 0) +
            (if b g && b ((swap 0 1)⁻¹ * g) then 1 else 0)) : ℕ) : ℂ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [show (Finset.univ : Finset H) = {1, ⟨swap 0 1, hs⟩} from huniv, Finset.sum_pair hne]
      simp only [hf, mul_one, Subgroup.coe_one, inv_one, one_mul, Nat.cast_add]
      cases b g <;> cases b ((swap 0 1)⁻¹ * g) <;> simp
    have hb₂ : ∀ g, f₂ g = if b₂ g then 1 else 0 := fun g ↦ by
      change (if g 2 = 2 ∧ g 3 = 3 then (1 : ℂ) else 0) = _
      simp [b₂, Bool.and_eq_true, beq_iff_eq]
    rw [hb b₁ f₁ (fun g ↦ hb₂ (σ₀ * g)), hb b₂ f₂ hb₂] at hsum
    exact absurd (Nat.cast_injective hsum) (by decide)
  obtain ⟨lam, hlam⟩ := hex
  refine ⟨A₁, A₂, lam, fun i ↦ hloop₂ (σ₀ i), hloop₂, ⟨σ₀, fun _ _ ↦ rfl⟩, hlam, ?_⟩
  rwa [reducedSkewSpectrum_leftTranslate (f₁ := f₁) (f₂ := f₂) σ₀ (fun _ ↦ rfl) 1
      lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) H, ← hU₂_eq_R₂ lam]

/-! ### Part 4: Doubly-Reduced $k$-Spectrum and Precomputation Target $s^{(k)}$ -/

section DoublyReducedAndPrecomp

/-- Canonical ordered tuple of double-coset representatives associated to an unordered
$(k - 2)$-element combination $S \subseteq \mathrm{Fin}\,7$. -/
def combDoubleCosetTuple {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (S : {S : Finset (Fin 7) // S.card = k - 2}) (l : Fin (k - 2)) : Perm (Fin n) :=
  Perm.doubleCosetRep n hn (S.1.orderEmbOfFin S.2 l)

theorem combDoubleCosetTuple_def {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (S : {S : Finset (Fin 7) // S.card = k - 2}) :
    combDoubleCosetTuple hn k S =
      fun l ↦ Perm.doubleCosetRep n hn (S.1.orderEmbOfFin S.2 l) := (rfl)

@[simp, grind =]
theorem combDoubleCosetTuple_apply {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (S : {S : Finset (Fin 7) // S.card = k - 2}) (l : Fin (k - 2)) :
    combDoubleCosetTuple hn k S l = Perm.doubleCosetRep n hn (S.1.orderEmbOfFin S.2 l) := (rfl)

/-- Doubly-Reduced Multi-Orbit $k$-Spectrum on $S_n$ ($n \ge 4, k \ge 2$), evaluated on an
unordered $(k - 2)$-element combination $S$ of the seven double-coset representatives in
$S_{n-2} \backslash S_n / S_{n-2}$ and the Young orthogonal unitary representation
`lam.spechtUnitaryRep`. -/
noncomputable def doublyReducedKSpectrum {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → Fin d → ℂ) (S : {S : Finset (Fin 7) // S.card = k - 2})
    (lam : n.Partition) (I : Fin k → Fin d) :
    EuclideanSpace ℂ (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
      EuclideanSpace ℂ (TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  reducedKSpectrum k d hk f (combDoubleCosetTuple hn k S) lam.spechtUnitaryRep
    (Perm.finTwoLastStabilizer n) I

theorem doublyReducedKSpectrum_def {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → Fin d → ℂ) (S : {S : Finset (Fin 7) // S.card = k - 2})
    (lam : n.Partition) (I : Fin k → Fin d) :
    doublyReducedKSpectrum hn k d hk f S lam I =
      reducedKSpectrum k d hk f (combDoubleCosetTuple hn k S) lam.spechtUnitaryRep
        (Perm.finTwoLastStabilizer n) I := (rfl)

/-- Left-translation invariance of `doublyReducedKSpectrum`. -/
theorem doublyReducedKSpectrum_eq_of_areLeftTranslateEquiv {n : ℕ} (hn : 4 ≤ n)
    (k d : ℕ) (hk : 2 ≤ k) {f₁ f₂ : Perm (Fin n) → Fin d → ℂ} (h : AreLeftTranslateEquiv f₁ f₂)
    (S : {S : Finset (Fin 7) // S.card = k - 2}) (lam : n.Partition) (I : Fin k → Fin d) :
    doublyReducedKSpectrum hn k d hk f₁ S lam I =
      doublyReducedKSpectrum hn k d hk f₂ S lam I :=
  reducedKSpectrum_eq_of_areLeftTranslateEquiv k d hk h lam (combDoubleCosetTuple hn k S)
    (Perm.finTwoLastStabilizer n) I

/-- Right-$H$-averaged correlation function
$s^{(k)}_{J, H}(G_{k-2}, \sigma) = |H|^{-1} \sum_{h \in H} r^{(k)}_J(G_{k-2}, \sigma h)$ over a
general finite subgroup $H \le G$. -/
noncomputable def sPrecompGeneral {G : Type*} [Group G] (k d : ℕ) (hk : 2 ≤ k)
    (f : G → Fin d → ℂ) (H : Subgroup G) [Fintype H]
    (Gtuple : Fin (k - 2) → G) (J : Fin (k - 1) → Fin d) (σ : G) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ h : H, kSpectrumRFun k d hk f Gtuple J (σ * h.1)

theorem sPrecompGeneral_def {G : Type*} [Group G] (k d : ℕ) (hk : 2 ≤ k)
    (f : G → Fin d → ℂ) (H : Subgroup G) [Fintype H]
    (Gtuple : Fin (k - 2) → G) (J : Fin (k - 1) → Fin d) (σ : G) :
    sPrecompGeneral k d hk f H Gtuple J σ =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, kSpectrumRFun k d hk f Gtuple J (σ * h.1) := (rfl)

/-- Precomputation target $s^{(k)}_{I_{k-1}}(G_{k-2}, \sigma)$ on $S_n$ (`eq: sk`): for
right-$S_{n-2}$-invariant $f$, equals $f_{I_{k-2}}(\sigma) \, |S_{n-2}|^{-1}
\sum_{h \in S_{n-2}} \prod_{l=0}^{k-3} f_{I_l}(\sigma h g_l)$. -/
noncomputable def sPrecomp {n : ℕ} (k d : ℕ) (hk : 2 ≤ k) (f : Perm (Fin n) → Fin d → ℂ)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (J : Fin (k - 1) → Fin d) (σ : Perm (Fin n)) : ℂ :=
  f σ (J ⟨k - 2, by omega⟩) * (Fintype.card (Perm.finTwoLastStabilizer n) : ℂ)⁻¹ *
    ∑ h : Perm.finTwoLastStabilizer n,
      ∏ l : Fin (k - 2), f (σ * h.1 * Gtuple l) (J (Fin.castLE (by omega) l))

theorem sPrecomp_def {n : ℕ} (k d : ℕ) (hk : 2 ≤ k) (f : Perm (Fin n) → Fin d → ℂ)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (J : Fin (k - 1) → Fin d) (σ : Perm (Fin n)) :
    sPrecomp k d hk f Gtuple J σ =
      f σ (J ⟨k - 2, by omega⟩) * (Fintype.card (Perm.finTwoLastStabilizer n) : ℂ)⁻¹ *
        ∑ h : Perm.finTwoLastStabilizer n,
          ∏ l : Fin (k - 2), f (σ * h.1 * Gtuple l) (J (Fin.castLE (by omega) l)) := (rfl)

end DoublyReducedAndPrecomp
end Papers.arxiv_2505_23609
