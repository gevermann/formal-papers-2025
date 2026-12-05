module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ares Fabregat-Hernández, Javier Palanca,
   Vicent Botti, "Transparent Semantic Spaces: A Categorical Approach to Explainable Word
   Embeddings", arXiv:2508.20701 (v1), https://arxiv.org/abs/2508.20701. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2508_20701.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Word Embeddings, Divergences, and Refuted Claims for Section 4 (`arXiv:2508.20701v1`)

Formalizes Section 4 (`sec:WE`) of Fabregat-Hernández, Palanca, and Botti (`arXiv:2508.20701v1`)
under standard Lean axioms: `EquivalentConfig` (`Remark 4.2`), `WordEmb` (`Emb`, `Def. 4.3`),
`Decoration` (`Def. 4.4`), `EmbDivergence` (`Def. 4.5`), `klObjDiv`/`klMorphDiv` (`Exa. 4.6`),
`EquivEmbeddings` (`Def. 4.7`), GloVe/Word2Vec/MDS losses, similarity & word bias, sound
identities, and formal disproofs of Lemma 4.10 (`lem:convergence`), Theorem 4.12 (`thm:main`) &
Remark 4.13, and Corollary 4.17 (`cor:biasred`) for GloVe and Word2Vec.
-/

public section

namespace Papers.arxiv_2508_20701

open CategoryTheory MonoidalCategory
open scoped ENNReal InnerProductSpace

section CategoriesAndDivergences
universe u v w
open scoped Papers.arxiv_2508_20701

/-- Two configurations `(X, C_X)` and `(Y, C_Y)` are equivalent (`Remark 4.2`) if a
homeomorphism `e : X ≃ₜ Y` scales distances by `c > 0` with `e '' C_X = C_Y`. -/
def EquivalentConfig (X Y : Config.{u}) : Prop :=
  ∃ (e : X.carrier ≃ₜ Y.carrier) (c : ℝ), 0 < c ∧
    (∀ x₁ x₂ : X.carrier, dist (e x₁) (e x₂) = c * dist x₁ x₂) ∧ e '' X.points = Y.points
lemma equivalentConfig_iff (X Y : Config.{u}) : EquivalentConfig X Y ↔
    ∃ (e : X.carrier ≃ₜ Y.carrier) (c : ℝ), 0 < c ∧
      (∀ x₁ x₂, dist (e x₁) (e x₂) = c * dist x₁ x₂) ∧ e '' X.points = Y.points := by rfl
theorem equivalentConfig_refl (X : Config.{u}) : EquivalentConfig X X :=
  ⟨Homeomorph.refl X.carrier, 1, zero_lt_one, fun _ _ => by simp, by simp⟩
theorem equivalentConfig_symm {X Y : Config.{u}} (h : EquivalentConfig X Y) :
    EquivalentConfig Y X := by
  rcases h with ⟨e, c, hc, hd, hi⟩
  refine ⟨e.symm, c⁻¹, inv_pos.mpr hc, fun y₁ y₂ => ?_, by rw [← hi, Set.image_image]; simp⟩
  have h1 := hd (e.symm y₁) (e.symm y₂)
  simp only [Homeomorph.apply_symm_apply] at h1; rw [h1, inv_mul_cancel_left₀ hc.ne']
theorem equivalentConfig_trans {X Y Z : Config.{u}}
    (h₁ : EquivalentConfig X Y) (h₂ : EquivalentConfig Y Z) : EquivalentConfig X Z := by
  rcases h₁ with ⟨e₁, c₁, hc₁, hd₁, hi₁⟩; rcases h₂ with ⟨e₂, c₂, hc₂, hd₂, hi₂⟩
  exact ⟨e₁.trans e₂, c₂ * c₁, mul_pos hc₂ hc₁, fun x₁ x₂ => by simp [hd₂, hd₁, mul_assoc],
    by rw [← hi₂, ← hi₁, Set.image_image]; rfl⟩

/-- Linear configuration equivalence (`Remark 4.2`) via a continuous linear equivalence scaling
distances by `c > 0` and mapping `C_X` onto `C_Y`. -/
def LinearEquivalentConfig {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C_X : Set E) (C_Y : Set F) : Prop :=
  ∃ (e : E ≃L[ℝ] F) (c : ℝ), 0 < c ∧
    (∀ x₁ x₂ : E, dist (e x₁) (e x₂) = c * dist x₁ x₂) ∧ e '' C_X = C_Y
lemma linearEquivalentConfig_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C_X : Set E) (C_Y : Set F) :
    LinearEquivalentConfig C_X C_Y ↔ ∃ (e : E ≃L[ℝ] F) (c : ℝ), 0 < c ∧
      (∀ x₁ x₂ : E, dist (e x₁) (e x₂) = c * dist x₁ x₂) ∧ e '' C_X = C_Y := by rfl

/-- An object of `Emb` (`Def 4.3`): semantic space `P`, configuration `(X, C_X)`, and `V → X`. -/
structure WordEmb (V : Type w) : Type (max u w + 1) where
  /-- Underlying semantic space endomorphism `P`. -/
  sem : ProbMatrix V V
  /-- Target configuration `(X, C_X)`. -/
  conf : Config.{u}
  /-- Embedding map sending words in `V` to configuration points. -/
  embed : V → conf.carrier
  /-- Every embedded word lies in `C_X`. -/
  embed_mem : ∀ i, embed i ∈ conf.points

/-- A morphism in `Emb` (`Def 4.3`) is a commutative square `(h, r)` between word embeddings. -/
@[ext]
structure WordEmbHom {V : Type w} (E₁ E₂ : WordEmb.{u, w} V) : Type (max u w) where
  /-- Vocabulary transition associated with the change of semantic spaces `P → P'`. -/
  vocabMap : V → V
  /-- Configuration morphism `r : (X, C_X) ⟶ (Y, C_Y)`. -/
  confHom : E₁.conf ⟶ E₂.conf
  /-- Commutativity of the embedding square `r ∘ E₁ = E₂ ∘ h`. -/
  comm : ∀ i, confHom.toFun (E₁.embed i) = E₂.embed (vocabMap i)

/-- Category structure on `WordEmb V` (`Def 4.3`). -/
scoped instance instCategoryWordEmb {V : Type w} : Category (WordEmb.{u, w} V) where
  Hom := WordEmbHom; id E := ⟨id, 𝟙 E.conf, fun _ => rfl⟩
  comp f g := ⟨g.vocabMap ∘ f.vocabMap, f.confHom ≫ g.confHom,
    fun i => by simp [configHom_comp_toFun, f.comm, g.comm]⟩
  id_comp f := (by cases f; ext <;> simp); comp_id f := (by cases f; ext <;> simp)
  assoc f g h := by cases f; cases g; cases h; ext <;> simp
@[simp] lemma wordEmbHom_id_vocabMap {V : Type w} (E : WordEmb.{u, w} V) :
    (𝟙 E : WordEmbHom E E).vocabMap = id := by rfl
@[simp] lemma wordEmbHom_id_confHom {V : Type w} (E : WordEmb.{u, w} V) :
    (𝟙 E : WordEmbHom E E).confHom = 𝟙 E.conf := by rfl
@[simp] lemma wordEmbHom_comp_vocabMap {V : Type w} {E₁ E₂ E₃ : WordEmb.{u, w} V}
    (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) : (f ≫ g).vocabMap = g.vocabMap ∘ f.vocabMap := by rfl
@[simp] lemma wordEmbHom_comp_confHom {V : Type w} {E₁ E₂ E₃ : WordEmb.{u, w} V}
    (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) : (f ≫ g).confHom = f.confHom ≫ g.confHom := by rfl

section ENNRealDual
open OrderDual
/-- Monoidal category structure on `([0, +∞], ≥, +)` (`ℝ≥0∞ᵒᵈ`) for decorations (`Def 4.4`). -/
scoped instance instMonoidalCategoryENNRealDual : MonoidalCategory ℝ≥0∞ᵒᵈ where
  tensorObj a b := toDual (ofDual a + ofDual b)
  whiskerLeft _ _ _ f := homOfLE (add_le_add le_rfl (leOfHom f))
  whiskerRight f _ := homOfLE (add_le_add (leOfHom f) le_rfl)
  tensorHom f g := homOfLE (add_le_add (leOfHom f) (leOfHom g))
  tensorUnit := toDual (0 : ℝ≥0∞)
  associator a b c := ⟨homOfLE (add_assoc (ofDual a) (ofDual b) (ofDual c)).symm.le,
    homOfLE (add_assoc (ofDual a) (ofDual b) (ofDual c)).le, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  leftUnitor a := ⟨homOfLE (zero_add (ofDual a)).symm.le, homOfLE (zero_add (ofDual a)).le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor a := ⟨homOfLE (add_zero (ofDual a)).symm.le, homOfLE (add_zero (ofDual a)).le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _; id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _; id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _; triangle _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _; pentagon _ _ _ _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
end ENNRealDual

/-- An `F`-decoration of a category `A` into a (monoidal) category `M` (`Def 4.4`,
`def:deco`). -/
abbrev Decoration (A : Type u) [Category.{v} A] (M : Type*) [Category M] := A ⥤ M

/-- A Lawvere-metric divergence on `WordEmb V` (`Def 4.5`). -/
structure EmbDivergence (V : Type w) : Type (max u w + 1) where
  /-- Pairwise divergence `D(E₁ ‖ E₂) ∈ [0, +∞]`. -/
  div : WordEmb.{u, w} V → WordEmb.{u, w} V → ℝ≥0∞
  /-- Self-divergence vanishes: `D(E ‖ E) = 0`. -/
  div_self : ∀ E, div E E = 0
  /-- Lawvere triangle inequality: `D(E₁ ‖ E₃) ≤ D(E₁ ‖ E₂) + D(E₂ ‖ E₃)`. -/
  div_triangle : ∀ E₁ E₂ E₃, div E₁ E₃ ≤ div E₁ E₂ + div E₂ E₃

/-- Every `EmbDivergence` induces an `ℝ≥0∞ᵒᵈ`-enriched (Lawvere metric) structure (`Exa 4.6`). -/
@[instance_reducible]
def EmbDivergence.toEnrichedCategory {V : Type w} (D : EmbDivergence.{u, w} V) :
    EnrichedCategory ℝ≥0∞ᵒᵈ (WordEmb.{u, w} V) where
  Hom E₁ E₂ := OrderDual.toDual (D.div E₁ E₂)
  id E := homOfLE (D.div_self E).le; comp E₁ E₂ E₃ := homOfLE (D.div_triangle E₁ E₂ E₃)
  id_comp _ _ := Subsingleton.elim _ _; comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

section KLDiv
variable {V : Type*} [Fintype V] [LinearOrder V]
/-- Object-level KL divergence `∑_{i < j} p_{ij} |ln(p_{ij}) + d_{ij}|` (`Exa 4.6`, Eq. (17)). -/
noncomputable def klObjDiv (E : WordEmb.{u} V) : ℝ := ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·),
  E.sem.toMatrix i j * |Real.log (E.sem.toMatrix i j) + dist (E.embed i) (E.embed j)|
lemma klObjDiv_def (E : WordEmb.{u} V) : klObjDiv E = ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·),
    E.sem.toMatrix i j * |Real.log (E.sem.toMatrix i j) + dist (E.embed i) (E.embed j)| := by rfl
/-- Morphism-level KL-like divergence `D_KL(f ‖ g) = |D_KL(f) - D_KL(g)|` (`Exa 4.6`). -/
noncomputable def klMorphDiv (E₁ E₂ : WordEmb.{u} V) : ℝ := |klObjDiv E₁ - klObjDiv E₂|
lemma klMorphDiv_def (E₁ E₂ : WordEmb.{u} V) :
    klMorphDiv E₁ E₂ = |klObjDiv E₁ - klObjDiv E₂| := by rfl
lemma klMorphDiv_nonneg (E₁ E₂ : WordEmb.{u} V) : 0 ≤ klMorphDiv E₁ E₂ := abs_nonneg _
@[simp] lemma klMorphDiv_self (E : WordEmb.{u} V) : klMorphDiv E E = 0 := by simp [klMorphDiv_def]
lemma klMorphDiv_symm (E₁ E₂ : WordEmb.{u} V) : klMorphDiv E₁ E₂ = klMorphDiv E₂ E₁ := by
  rw [klMorphDiv_def, klMorphDiv_def, abs_sub_comm]
theorem klMorphDiv_triangle (E₁ E₂ E₃ : WordEmb.{u} V) :
    klMorphDiv E₁ E₃ ≤ klMorphDiv E₁ E₂ + klMorphDiv E₂ E₃ := abs_sub_le _ _ _
/-- The KL divergence `D_KL(E₁ ‖ E₂)` packaged as an `EmbDivergence` (`Exa 4.6`). -/
noncomputable def klEmbDivergence : EmbDivergence.{u} V where
  div E₁ E₂ := ENNReal.ofReal (klMorphDiv E₁ E₂); div_self E := by simp
  div_triangle E₁ E₂ E₃ := (ENNReal.ofReal_le_ofReal (klMorphDiv_triangle E₁ E₂ E₃)).trans_eq
    (ENNReal.ofReal_add (klMorphDiv_nonneg E₁ E₂) (klMorphDiv_nonneg E₂ E₃))
@[simp] lemma klEmbDivergence_div (E₁ E₂ : WordEmb.{u} V) :
    klEmbDivergence.div E₁ E₂ = ENNReal.ofReal (klMorphDiv E₁ E₂) := by rfl
end KLDiv

/-- Two embeddings are equivalent with respect to `D` (`Def 4.7`) when `D(E₁ ‖ E₂) = 0`. -/
def EquivEmbeddings {V : Type w} (D : EmbDivergence.{u, w} V)
    (E₁ E₂ : WordEmb.{u, w} V) : Prop := D.div E₁ E₂ = 0
lemma equivEmbeddings_iff {V : Type w} (D : EmbDivergence.{u, w} V)
    (E₁ E₂ : WordEmb.{u, w} V) : EquivEmbeddings D E₁ E₂ ↔ D.div E₁ E₂ = 0 := by rfl
@[simp] lemma equivEmbeddings_self {V : Type w} (D : EmbDivergence.{u, w} V)
    (E : WordEmb.{u, w} V) : EquivEmbeddings D E E := D.div_self E
end CategoriesAndDivergences

section GloveDist
variable {V : Type*} (P : Matrix V V ℝ)
/-- Squared GloVe dissimilarity `log ((P_{ii} P_{kk}) / (P_{ik} P_{ki}))` (`Exa 4.9.1`). -/
noncomputable def gloveDistSq : Matrix V V ℝ :=
  Matrix.of fun i k => Real.log ((P i i * P k k) / (P i k * P k i))
lemma gloveDistSq_apply (i k : V) :
    gloveDistSq P i k = Real.log ((P i i * P k k) / (P i k * P k i)) := by rfl
lemma gloveDistSq_symm (i k : V) : gloveDistSq P i k = gloveDistSq P k i := by
  rw [gloveDistSq_apply, gloveDistSq_apply, mul_comm (P i i), mul_comm (P i k)]
@[simp] lemma gloveDistSq_self {i : V} (h : P i i ≠ 0) : gloveDistSq P i i = 0 := by
  rw [gloveDistSq_apply, div_self (mul_ne_zero h h), Real.log_one]
/-- GloVe dissimilarity `d_GV(i, k) = sqrt(gloveDistSq P i k)` (`Exa 4.9.1`). -/
noncomputable def gloveDist : Matrix V V ℝ := Matrix.of fun i k => Real.sqrt (gloveDistSq P i k)
lemma gloveDist_apply (i k : V) : gloveDist P i k = Real.sqrt (gloveDistSq P i k) := by rfl
lemma gloveDist_symm (i k : V) : gloveDist P i k = gloveDist P k i := by
  rw [gloveDist_apply, gloveDist_apply, gloveDistSq_symm]
@[simp] lemma gloveDist_self {i : V} (h : P i i ≠ 0) : gloveDist P i i = 0 := by
  rw [gloveDist_apply, gloveDistSq_self P h, Real.sqrt_zero]
lemma gloveDist_nonneg (i k : V) : 0 ≤ gloveDist P i k := Real.sqrt_nonneg _
end GloveDist

/-- Weighted GloVe objective `∑_{i,j} W_{ij} (d_{ij} - dist(v_i, v_j))^2` (`Exa 4.9.1`). -/
noncomputable def gloveLoss {V E : Type*} [Fintype V] [PseudoMetricSpace E]
    (W d : Matrix V V ℝ) (v : V → E) : ℝ := ∑ i, ∑ j, W i j * (d i j - dist (v i) (v j)) ^ 2
lemma gloveLoss_def {V E : Type*} [Fintype V] [PseudoMetricSpace E] (W d : Matrix V V ℝ)
    (v : V → E) : gloveLoss W d v = ∑ i, ∑ j, W i j * (d i j - dist (v i) (v j)) ^ 2 := by rfl

section W2VSoftmax
variable {V E : Type*} [Fintype V] [Inner ℝ E]
/-- Word2Vec softmax probability matrix (`Exa 4.9.2`), built from `Finset.softmax`. -/
noncomputable def w2vSoftmaxMatrix (v : V → E) : Matrix V V ℝ :=
  Matrix.of fun i j => Finset.univ.softmax (fun k => ⟪v i, v k⟫_ℝ) j
lemma w2vSoftmaxMatrix_apply (v : V → E) (i j : V) :
    w2vSoftmaxMatrix v i j = Finset.univ.softmax (fun k => ⟪v i, v k⟫_ℝ) j := by rfl
lemma w2vSoftmaxMatrix_nonneg (v : V → E) (i j : V) : 0 ≤ w2vSoftmaxMatrix v i j := by
  rw [w2vSoftmaxMatrix_apply]; exact Finset.softmax_nonneg _ _ _
lemma w2vSoftmaxMatrix_pos (v : V → E) (i j : V) : 0 < w2vSoftmaxMatrix v i j := by
  rw [w2vSoftmaxMatrix_apply]; exact Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ _ _
lemma sum_w2vSoftmaxMatrix (v : V → E) (i : V) : ∑ j, w2vSoftmaxMatrix v i j = 1 := by
  simp_rw [w2vSoftmaxMatrix_apply]; exact Finset.sum_softmax ⟨i, Finset.mem_univ i⟩ _
lemma isRectRowStochastic_w2vSoftmaxMatrix (v : V → E) :
    IsRectRowStochastic (w2vSoftmaxMatrix v) :=
  (isRectRowStochastic_iff _).mpr ⟨w2vSoftmaxMatrix_nonneg v, sum_w2vSoftmaxMatrix v⟩
end W2VSoftmax

/-- Shannon row-summed entropy `H(Q) = - ∑_{i,j} Q_{ij} log(Q_{ij})` (`Thm 4.12`). -/
noncomputable def rowEntropy {V : Type*} [Fintype V] (Q : Matrix V V ℝ) : ℝ :=
  -∑ i, ∑ j, Q i j * Real.log (Q i j)
lemma rowEntropy_def {V : Type*} [Fintype V] (Q : Matrix V V ℝ) :
    rowEntropy Q = -∑ i, ∑ j, Q i j * Real.log (Q i j) := by rfl
/-- Word2Vec cross-entropy objective `D_W2V(Q, v) = - ∑_{i,j} Q_{ij} log S_{ij}` (`Thm 4.12`). -/
noncomputable def w2vCrossEntropy {V E : Type*} [Fintype V] [Inner ℝ E]
    (Q : Matrix V V ℝ) (v : V → E) : ℝ := -∑ i, ∑ j, Q i j * Real.log (w2vSoftmaxMatrix v i j)
lemma w2vCrossEntropy_def {V E : Type*} [Fintype V] [Inner ℝ E] (Q : Matrix V V ℝ) (v : V → E) :
    w2vCrossEntropy Q v = -∑ i, ∑ j, Q i j * Real.log (w2vSoftmaxMatrix v i j) := by rfl
/-- Weighted Word2Vec cross-entropy `- ∑_{i,j} W_{ij} Q_{ij} log S_{ij}` (`Remark 4.13`). -/
noncomputable def w2vWeightedCrossEntropy {V E : Type*} [Fintype V] [Inner ℝ E]
    (W Q : Matrix V V ℝ) (v : V → E) : ℝ :=
  -∑ i, ∑ j, W i j * Q i j * Real.log (w2vSoftmaxMatrix v i j)
lemma w2vWeightedCrossEntropy_def {V E : Type*} [Fintype V] [Inner ℝ E]
    (W Q : Matrix V V ℝ) (v : V → E) : w2vWeightedCrossEntropy W Q v =
      -∑ i, ∑ j, W i j * Q i j * Real.log (w2vSoftmaxMatrix v i j) := by rfl

section MDSDefs
variable {V E : Type*} [Fintype V] [PseudoMetricSpace E]
/-- Squared metric MDS stress `∑_{i,j} (d_{ij} - dist(v_i, v_j))^2` (`Exa 4.9.3`). -/
noncomputable def mdsStressSq (d : Matrix V V ℝ) (v : V → E) : ℝ :=
  ∑ i, ∑ j, (d i j - dist (v i) (v j)) ^ 2
lemma mdsStressSq_def (d : Matrix V V ℝ) (v : V → E) :
    mdsStressSq d v = ∑ i, ∑ j, (d i j - dist (v i) (v j)) ^ 2 := by rfl
lemma mdsStressSq_eq_gloveLoss_one (d : Matrix V V ℝ) (v : V → E) :
    mdsStressSq d v = gloveLoss (Matrix.of fun _ _ => 1) d v := by
  simp [mdsStressSq_def, gloveLoss_def]
lemma mdsStressSq_eq_sum_filter_ne [DecidableEq V] {d : Matrix V V ℝ} (hd : ∀ i, d i i = 0)
    (v : V → E) : mdsStressSq d v =
      ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), (d i j - dist (v i) (v j)) ^ 2 := by
  rw [mdsStressSq_def]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ i), add_eq_left]
  exact Finset.sum_eq_zero fun j hj => by
    obtain rfl : j = i := not_not.mp (Finset.mem_filter.mp hj).2; simp [hd]
/-- Metric MDS stress `D_MDS = sqrt(mdsStressSq d v)` (`Exa 4.9.3`, Eq. (27)). -/
noncomputable def mdsStress (d : Matrix V V ℝ) (v : V → E) : ℝ := Real.sqrt (mdsStressSq d v)
lemma mdsStress_def (d : Matrix V V ℝ) (v : V → E) :
    mdsStress d v = Real.sqrt (mdsStressSq d v) := by rfl
lemma mdsStressSq_nonneg (d : Matrix V V ℝ) (v : V → E) : 0 ≤ mdsStressSq d v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
end MDSDefs

/-- Sound GloVe Gram identity (`Exa 4.9.1`, Eqs. (22)–(24)): for positive `P` and symmetrized
log-bilinear Gram matrix `G`, `G_{ii} - 2 G_{ik} + G_{kk} = gloveDistSq P i k`. -/
theorem glove_gram_distSq_eq {V : Type*} (P : Matrix V V ℝ) (hP : ∀ i j, 0 < P i j)
    (a b : V → ℝ) (G : Matrix V V ℝ) (hG : ∀ i k, G i k = (Real.log (P i k) +
      Real.log (P k i)) / 2 + (a i + b k + a k + b i) / 2) (i k : V) :
    G i i - 2 * G i k + G k k = gloveDistSq P i k := by
  rw [hG i i, hG i k, hG k k, gloveDistSq_apply,
    Real.log_div (mul_pos (hP i i) (hP k k)).ne' (mul_pos (hP i k) (hP k i)).ne',
    Real.log_mul (hP i i).ne' (hP k k).ne', Real.log_mul (hP i k).ne' (hP k i).ne']; ring

private lemma neg_sum_mul_log_softmax {V E : Type*} [Fintype V] [Inner ℝ E]
    {w : V → ℝ} (hw : ∑ j, w j = 1) (v : V → E) (i : V) :
    -∑ j, w j * Real.log (w2vSoftmaxMatrix v i j) =
      Finset.univ.logSumExp (fun k => ⟪v i, v k⟫_ℝ) - ∑ j, w j * ⟪v i, v j⟫_ℝ := by
  simp_rw [w2vSoftmaxMatrix_apply, Finset.log_softmax ⟨i, Finset.mem_univ i⟩, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]; ring

/-- Sound Word2Vec cross-entropy / KL identity (`Thm 4.12` proof): for row-stochastic `Q`,
`D_W2V(Q, v) = H(Q) + ∑_{i,j} S_{ij} klFun(Q_{ij} / S_{ij})`. -/
theorem w2vCrossEntropy_eq_entropy_add_kl {V E : Type*} [Fintype V] [Inner ℝ E]
    {Q : Matrix V V ℝ} (hQ : IsRectRowStochastic Q) (v : V → E) :
    w2vCrossEntropy Q v = rowEntropy Q + ∑ i, ∑ j, w2vSoftmaxMatrix v i j *
      InformationTheory.klFun (Q i j / w2vSoftmaxMatrix v i j) := by
  have hQ' := (isRectRowStochastic_iff Q).mp hQ
  rw [w2vCrossEntropy_def, rowEntropy_def, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  have hkl := Finset.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun
    ((Finset.isSimplexWeightOn_iff).mpr ⟨fun j _ => hQ'.1 i j, hQ'.2 i⟩) (fun k => ⟪v i, v k⟫_ℝ)
  rw [neg_sum_mul_log_softmax (hQ'.2 i) v i]; simp_rw [w2vSoftmaxMatrix_apply]; linarith
private lemma w2v_kl_nonneg {V E : Type*} [Fintype V] [Inner ℝ E] {Q : Matrix V V ℝ}
    (hQ : IsRectRowStochastic Q) (v : V → E) (i j : V) :
    0 ≤ w2vSoftmaxMatrix v i j * InformationTheory.klFun (Q i j / w2vSoftmaxMatrix v i j) :=
  mul_nonneg (w2vSoftmaxMatrix_nonneg v i j) (InformationTheory.klFun_nonneg
    (div_nonneg (((isRectRowStochastic_iff Q).mp hQ).1 i j) (w2vSoftmaxMatrix_nonneg v i j)))
/-- Sound Gibbs inequality for Word2Vec: `H(Q) ≤ D_W2V(Q, v)` for row-stochastic `Q`. -/
theorem w2vCrossEntropy_ge_entropy {V E : Type*} [Fintype V] [Inner ℝ E]
    {Q : Matrix V V ℝ} (hQ : IsRectRowStochastic Q) (v : V → E) :
    rowEntropy Q ≤ w2vCrossEntropy Q v := by
  rw [w2vCrossEntropy_eq_entropy_add_kl hQ v]
  exact le_add_of_nonneg_right <|
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => w2v_kl_nonneg hQ v i j

/-- Sound Word2Vec optimality characterization (`Thm 4.12` proof): `D_W2V(Q, v) = H(Q)` if and
only if `w2vSoftmaxMatrix v = Q`. -/
theorem w2vCrossEntropy_eq_entropy_iff {V E : Type*} [Fintype V] [Inner ℝ E]
    {Q : Matrix V V ℝ} (hQ : IsRectRowStochastic Q) (v : V → E) :
    w2vCrossEntropy Q v = rowEntropy Q ↔ w2vSoftmaxMatrix v = Q := by
  rw [w2vCrossEntropy_eq_entropy_add_kl hQ v, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => Finset.sum_nonneg fun j _ => w2v_kl_nonneg hQ v i j]
  refine ⟨fun h => Matrix.ext fun i j => ?_, fun h i _ => Finset.sum_eq_zero fun j _ => ?_⟩
  · have hpos := w2vSoftmaxMatrix_pos v i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => w2v_kl_nonneg hQ v i j).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    rw [mul_eq_zero, or_iff_right hpos.ne', InformationTheory.klFun_eq_zero_iff
      (div_nonneg (((isRectRowStochastic_iff Q).mp hQ).1 i j) hpos.le),
      div_eq_one_iff_eq hpos.ne'] at hi; exact hi.symm
  · simp [← h, div_self (w2vSoftmaxMatrix_pos v i j).ne', InformationTheory.klFun_one]
private lemma w2v_realized_isMinOn {V E : Type*} [Fintype V] [Inner ℝ E] (v : V → E) :
    IsMinOn (w2vCrossEntropy (w2vSoftmaxMatrix v)) Set.univ v :=
  isMinOn_iff.mpr fun w _ => by
    have hS := isRectRowStochastic_w2vSoftmaxMatrix v
    rw [(w2vCrossEntropy_eq_entropy_iff hS v).mpr rfl]; exact w2vCrossEntropy_ge_entropy hS w
/-- Exact softmax log-ratio / squared-distance identity (`Thm 4.12` proof): for `S = softmax(v)`,
`gloveDistSq S i k = dist (v i) (v k) ^ 2`. -/
theorem softmax_log_ratio_eq_dist_sq {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : V → E) (i k : V) :
    gloveDistSq (w2vSoftmaxMatrix v) i k = dist (v i) (v k) ^ 2 := by
  have hp (a b : V) : w2vSoftmaxMatrix v a b ≠ 0 := (w2vSoftmaxMatrix_pos v a b).ne'
  have hl (a b : V) : Real.log (w2vSoftmaxMatrix v a b) = ⟪v a, v b⟫_ℝ -
      Finset.univ.logSumExp (fun r => ⟪v a, v r⟫_ℝ) := by
    rw [w2vSoftmaxMatrix_apply, Finset.log_softmax ⟨a, Finset.mem_univ a⟩]
  rw [gloveDistSq_apply, Real.log_div (mul_ne_zero (hp i i) (hp k k))
    (mul_ne_zero (hp i k) (hp k i)), Real.log_mul (hp i i) (hp k k), Real.log_mul (hp i k)
    (hp k i), hl i i, hl k k, hl i k, hl k i, dist_eq_norm, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_comm (v k) (v i)]; ring

/-- A similarity matrix `S` (`§4`, L802–807) is symmetric with `1`s on the diagonal. -/
@[ext]
structure SimilarityMatrix (V : Type*) where
  /-- Underlying `V × V` matrix. -/
  toMatrix : Matrix V V ℝ
  /-- Symmetry `Sᵀ = S`. -/
  symm : Matrix.transpose toMatrix = toMatrix
  /-- Unit diagonal `S_{ii} = 1`. -/
  diag_one : ∀ i, toMatrix i i = 1
lemma similarityMatrix_apply_symm {V : Type*} (S : SimilarityMatrix V) (i j : V) :
    S.toMatrix j i = S.toMatrix i j := by
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun S.symm i) j
@[simp] lemma similarityMatrix_diag {V : Type*} (S : SimilarityMatrix V) (i : V) :
    S.toMatrix i i = 1 := S.diag_one i

/-- Word bias `b_i(k, j) = S_{ik} / S_{ij}` (`Def 4.15`, `def:bias`). -/
noncomputable def wordBias {V : Type*} (S : SimilarityMatrix V) (i k j : V) : ℝ :=
  S.toMatrix i k / S.toMatrix i j
lemma wordBias_def {V : Type*} (S : SimilarityMatrix V) (i k j : V) :
    wordBias S i k j = S.toMatrix i k / S.toMatrix i j := by rfl

/-- GloVe similarity matrix `S_{ik} = (P_{ii} P_{kk}) / (P_{ik} P_{ki})` (`Exa 4.14.1`). -/
noncomputable def gloveSimMatrix {V : Type*} (P : Matrix V V ℝ) (hP : ∀ i j, P i j ≠ 0) :
    SimilarityMatrix V where
  toMatrix := Matrix.of fun i k => (P i i * P k k) / (P i k * P k i)
  symm := by ext i k; simp [mul_comm (P i i), mul_comm (P i k)]
  diag_one i := div_self (mul_ne_zero (hP i i) (hP i i))
@[simp] lemma gloveSimMatrix_apply {V : Type*} (P : Matrix V V ℝ) (hP : ∀ i j, P i j ≠ 0)
    (i k : V) : (gloveSimMatrix P hP).toMatrix i k = (P i i * P k k) / (P i k * P k i) := by rfl

/-- Symmetrized sum similarity matrix `(P_{ij} + P_{ji}) / (P_{ii} + P_{jj})` (`Exa 4.14.2`). -/
noncomputable def symSumSimMatrix {V : Type*} (P : Matrix V V ℝ)
    (hP : ∀ i j, P i i + P j j ≠ 0) : SimilarityMatrix V where
  toMatrix := Matrix.of fun i j => (P i j + P j i) / (P i i + P j j)
  symm := by ext i j; simp [add_comm (P i j), add_comm (P i i)]
  diag_one i := div_self (hP i i)
@[simp] lemma symSumSimMatrix_apply {V : Type*} (P : Matrix V V ℝ)
    (hP : ∀ i j, P i i + P j j ≠ 0) (i j : V) :
    (symSumSimMatrix P hP).toMatrix i j = (P i j + P j i) / (P i i + P j j) := by rfl

/-- Sound implication in `Cor 4.17`: if `d_{ik}^2 = log(S_{ik})` with `d ≥ 0` and `S_{ij} ≠ 0`,
then `wordBias S i k j = 1` implies `d_{ik} = d_{ij}`. -/
theorem bias_eq_one_imp_dist_eq_of_formula {V : Type*} (S : SimilarityMatrix V)
    (d : Matrix V V ℝ) {i k j : V} (hd_ik : 0 ≤ d i k) (hd_ij : 0 ≤ d i j)
    (hsq_ik : d i k ^ 2 = Real.log (S.toMatrix i k))
    (hsq_ij : d i j ^ 2 = Real.log (S.toMatrix i j))
    (hS_ne : S.toMatrix i j ≠ 0) (hbias : wordBias S i k j = 1) : d i k = d i j := by
  rw [wordBias_def, div_eq_one_iff_eq hS_ne] at hbias
  exact (sq_eq_sq₀ hd_ik hd_ij).mp (by rw [hsq_ik, hsq_ij, hbias])

private noncomputable def unif2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2
private lemma unif2_stochastic : IsRectRowStochastic unif2 :=
  (isRectRowStochastic_iff _).mpr ⟨fun _ _ => by norm_num [unif2], fun _ => by simp [unif2]⟩
private noncomputable def unif3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ => 1 / 3
private lemma unif3_stochastic : IsRectRowStochastic unif3 :=
  (isRectRowStochastic_iff _).mpr ⟨fun _ _ => by norm_num [unif3], fun _ => by
    simp only [unif3, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num⟩

/-- Disproof 1 of Lemma 4.10 (`lem:convergence`): under `klMorphDiv` on a strictly positive
row-stochastic `P`, distinct injective embeddings with `Set.range eᵢ = Cᵢ` (`{0, 2, 4}` vs
`{0, 3/2, 4}`) have divergence `0 → 0` yet inequivalent configurations and no common limit. -/
theorem disproof_lem_convergence_pseudometric :
    ∃ (P : ProbMatrix (Fin 3) (Fin 3)) (C₀ C₁ : Set ℝ) (hC₀ : C₀.Finite) (hC₁ : C₁.Finite)
      (e₀ e₁ : Fin 3 → ℝ) (he₀ : ∀ i, e₀ i ∈ C₀) (he₁ : ∀ i, e₁ i ∈ C₁),
      let E₀ : WordEmb.{0} (Fin 3) := ⟨P, ⟨ℝ, C₀, hC₀⟩, e₀, he₀⟩
      let E₁ : WordEmb.{0} (Fin 3) := ⟨P, ⟨ℝ, C₁, hC₁⟩, e₁, he₁⟩
      IsRectRowStochastic P.toMatrix ∧ (∀ i j, 0 < P.toMatrix i j) ∧
      Set.range e₀ = C₀ ∧ Set.range e₁ = C₁ ∧ Function.Injective e₀ ∧ Function.Injective e₁ ∧
      (∀ _ : ℕ, klMorphDiv E₀ E₁ = 0) ∧
      Filter.Tendsto (fun _ : ℕ => klMorphDiv E₀ E₁) Filter.atTop (nhds 0) ∧
      C₀ ≠ C₁ ∧ ¬ EquivalentConfig E₀.conf E₁.conf ∧
      ¬ ∃ L : Fin 3 → ℝ, Filter.Tendsto (fun _ : ℕ => e₀) Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun _ : ℕ => e₁) Filter.atTop (nhds L) := by
  let P := toProbMatrix unif3 unif3_stochastic
  let C₀ : Set ℝ := {0, 2, 4}; let C₁ : Set ℝ := {0, 3 / 2, 4}
  let e₀ : Fin 3 → ℝ := ![0, 2, 4]; let e₁ : Fin 3 → ℝ := ![0, 3 / 2, 4]
  have hC₀ : C₀.Finite := ((Set.finite_singleton 4).insert 2).insert 0
  have hC₁ : C₁.Finite := ((Set.finite_singleton 4).insert (3 / 2)).insert 0
  refine ⟨P, C₀, C₁, hC₀, hC₁, e₀, e₁, fun i => by fin_cases i <;> simp [e₀, C₀],
    fun i => by fin_cases i <;> simp [e₁, C₁], ?_⟩
  intro E₀ E₁
  have hStoch : IsRectRowStochastic P.toMatrix := by
    simpa [P] using unif3_stochastic
  have hPos : ∀ i j, 0 < P.toMatrix i j := fun _ _ => by norm_num [P, unif3]
  have hRange0 : Set.range e₀ = C₀ := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, C₀, Set.mem_insert_iff,
      Set.mem_singleton_iff, e₀]; tauto
  have hRange1 : Set.range e₁ = C₁ := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, C₁, Set.mem_insert_iff,
      Set.mem_singleton_iff, e₁]; tauto
  have hinj0 : Function.Injective e₀ := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [e₀] at h ⊢
  have hinj1 : Function.Injective e₁ := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [e₁] at h
  have hlog3 : Real.log 3 < 3 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.add_one_lt_exp (by norm_num : (3 / 4 : ℝ) ≠ 0)
    have h2 : Real.exp (3 / 2 : ℝ) = Real.exp (3 / 4) * Real.exp (3 / 4) := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hkl0 : klObjDiv E₀ = (1 / 3) * (8 - 3 * Real.log 3) := by
    rw [klObjDiv_def, Fin.sum_univ_three]
    have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
    have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
    rw [hf0, hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
      add_zero]
    have hp : ∀ i j : Fin 3, E₀.sem.toMatrix i j = (3 : ℝ)⁻¹ := fun _ _ => by
      dsimp [E₀, P]; rw [toProbMatrix_toMatrix]; norm_num [unif3]
    have hlg : Real.log ((3 : ℝ)⁻¹) = -Real.log 3 := Real.log_inv 3
    have hd01 : dist (e₀ 0) (e₀ 1) = 2 := by simp [e₀, Real.dist_eq]
    have hd02 : dist (e₀ 0) (e₀ 2) = 4 := by simp [e₀, Real.dist_eq]
    have hd12 : dist (e₀ 1) (e₀ 2) = 2 := by simp [e₀, Real.dist_eq]; norm_num
    rw [hp, hp, hp, hlg, hd01, hd02, hd12,
      abs_of_nonneg (show 0 ≤ -Real.log 3 + 2 by linarith),
      abs_of_nonneg (show 0 ≤ -Real.log 3 + 4 by linarith)]; ring
  have hkl1 : klObjDiv E₁ = (1 / 3) * (8 - 3 * Real.log 3) := by
    rw [klObjDiv_def, Fin.sum_univ_three]
    have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
    have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
    rw [hf0, hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
      add_zero]
    have hp : ∀ i j : Fin 3, E₁.sem.toMatrix i j = (3 : ℝ)⁻¹ := fun _ _ => by
      dsimp [E₁, P]; rw [toProbMatrix_toMatrix]; norm_num [unif3]
    have hlg : Real.log ((3 : ℝ)⁻¹) = -Real.log 3 := Real.log_inv 3
    have hd01 : dist (e₁ 0) (e₁ 1) = 3 / 2 := by
      simp [e₁, Real.dist_eq, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hd02 : dist (e₁ 0) (e₁ 2) = 4 := by simp [e₁, Real.dist_eq]
    have hd12 : dist (e₁ 1) (e₁ 2) = 5 / 2 := by
      simp [e₁, Real.dist_eq, show (3 / 2 - 4 : ℝ) = -(5 / 2) by norm_num, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    rw [hp, hp, hp, hlg, hd01, hd02, hd12,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  have hdiv0 : klMorphDiv E₀ E₁ = 0 := by rw [klMorphDiv_def, hkl0, hkl1, sub_self, abs_zero]
  refine ⟨hStoch, hPos, hRange0, hRange1, hinj0, hinj1, fun _ => hdiv0, by simp [hdiv0],
    fun h => ?_, fun ⟨f, c, hc, hd, hi⟩ => ?_, fun ⟨L, hL⟩ => ?_⟩
  · exact absurd (by rw [← h]; simp [C₀] : (2 : ℝ) ∈ C₁) (by norm_num [C₁])
  · have hmem : ∀ x ∈ C₀, f x ∈ C₁ := fun x hx => by
      dsimp only [E₀, E₁] at hi; rw [← hi]; exact Set.mem_image_of_mem f hx
    have hf0 : f 0 ∈ C₁ := hmem 0 (by simp [C₀])
    have hf2 : f 2 ∈ C₁ := hmem 2 (by simp [C₀])
    have hf4 : f 4 ∈ C₁ := hmem 4 (by simp [C₀])
    simp only [C₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hf0 hf2 hf4
    have h02 : dist (f 2) (f 0) = dist (f 2) (f 4) := by
      rw [hd 2 0, hd 2 4, show dist (2 : ℝ) 0 = 2 by norm_num,
        show dist (2 : ℝ) 4 = 2 by norm_num [Real.dist_eq]]
    dsimp only [E₁] at h02
    have hne04 : f 0 ≠ f 4 := fun h => by
      have h0 : dist (f 0) (f 4) = 0 := by rw [h, dist_self]
      rw [hd 0 4, show dist (0 : ℝ) 4 = 4 by norm_num] at h0; linarith
    rcases hf2 with h2 | h2 | h2 <;> rcases hf0 with h0 | h0 | h0 <;>
      rcases hf4 with h4 | h4 | h4 <;>
      first
      | exact absurd (h0.trans h4.symm) hne04
      | (rw [h2, h0, h4] at h02; rw [Real.dist_eq, Real.dist_eq] at h02; norm_num at h02)
  · have hlim := congr_fun ((tendsto_nhds_unique tendsto_const_nhds hL.1).trans
      (tendsto_nhds_unique tendsto_const_nhds hL.2).symm) 1
    simp [e₀, e₁] at hlim; norm_num at hlim

/-- Disproof 2 of Lemma 4.10 (`lem:convergence`): even under a strictly positive row-stochastic
`P`, every `EmbDivergence`, `Set.range (e n) = C`, and pointwise Euclidean distance, identical
oscillating sequences have divergence `0 → 0` without converging. -/
theorem disproof_lem_convergence_oscillating :
    ∃ (P : ProbMatrix (Fin 2) (Fin 2)) (C : Set ℝ) (hC : C.Finite)
      (e e' : ℕ → Fin 2 → ℝ) (he : ∀ n i, e n i ∈ C) (he' : ∀ n i, e' n i ∈ C),
      let E : ℕ → WordEmb.{0} (Fin 2) := fun n => ⟨P, ⟨ℝ, C, hC⟩, e n, he n⟩
      let E' : ℕ → WordEmb.{0} (Fin 2) := fun n => ⟨P, ⟨ℝ, C, hC⟩, e' n, he' n⟩
      IsRectRowStochastic P.toMatrix ∧ (∀ i j, 0 < P.toMatrix i j) ∧
      (∀ n, Set.range (e n) = C ∧ Set.range (e' n) = C) ∧
      (∀ D : EmbDivergence.{0} (Fin 2),
        Filter.Tendsto (fun n => D.div (E n) (E' n)) Filter.atTop (nhds 0)) ∧
      (∀ n, ∑ i, dist (e n i) (e' n i) = 0) ∧
      ¬ ∃ L : Fin 2 → ℝ, Filter.Tendsto e Filter.atTop (nhds L) := by
  let e : ℕ → Fin 2 → ℝ := fun n => if Even n then ![0, 1] else ![1, 0]
  let P := toProbMatrix unif2 unif2_stochastic
  refine ⟨P, {0, 1}, (Set.finite_singleton 1).insert 0, e, e,
    fun n i => by dsimp [e]; split_ifs <;> fin_cases i <;> simp,
    fun n i => by dsimp [e]; split_ifs <;> fin_cases i <;> simp, ?_⟩
  intro E E'
  have hRng : ∀ n, Set.range (e n) = ({0, 1} : Set ℝ) := fun n => by
    ext x; dsimp [e]; split_ifs
    · simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨by simpa [P] using unif2_stochastic, fun _ _ => by norm_num [P, unif2],
    fun n => ⟨hRng n, hRng n⟩, fun D => by simp [E, E', D.div_self], fun _ => by simp,
    fun ⟨L, hL⟩ => ?_⟩
  have hL0 := (tendsto_pi_nhds.mp hL) 0
  have h0 := ((hL0.comp (Filter.tendsto_add_atTop_nat 1)).sub hL0).abs
  have h1 : (fun n => |e (n + 1) 0 - e n 0|) = fun _ => (1 : ℝ) := funext fun n => by
    simp only [e, Nat.even_add_one]; split_ifs <;> norm_num
  simp [h1] at h0

/-- Disproof 3 of Lemma 4.10 (`lem:convergence`): two decreasing, bounded-below divergence
sequences attaining a common global minimizer `eStar` (with `(E n).embed → eStar.embed`,
`D (E n) → sInf (Set.range D)`, and `D' (E n) → sInf (Set.range D')`) need not converge to the
same infimum (`1 ≠ 2`). -/
theorem disproof_lem_convergence_decreasing :
    ∃ (D D' : WordEmb.{0} (Fin 2) → ℝ) (P : ProbMatrix (Fin 2) (Fin 2))
      (C : ℕ → Set ℝ) (hC : ∀ n, (C n).Finite) (e : ℕ → Fin 2 → ℝ) (he : ∀ n i, e n i ∈ C n)
      (Cstar : Set ℝ) (hCstar : Cstar.Finite) (eStarVec : Fin 2 → ℝ)
      (heStar : ∀ i, eStarVec i ∈ Cstar),
      let E : ℕ → WordEmb.{0} (Fin 2) := fun n => ⟨P, ⟨ℝ, C n, hC n⟩, e n, he n⟩
      let eStar : WordEmb.{0} (Fin 2) := ⟨P, ⟨ℝ, Cstar, hCstar⟩, eStarVec, heStar⟩
      (∀ w, 0 ≤ D w ∧ 0 ≤ D' w) ∧ BddBelow (Set.range D) ∧ BddBelow (Set.range D') ∧
      IsMinOn D Set.univ eStar ∧ IsMinOn D' Set.univ eStar ∧
      (∀ w, IsMinOn D Set.univ w ↔ IsMinOn D' Set.univ w) ∧
      IsRectRowStochastic P.toMatrix ∧ (∀ i j, 0 < P.toMatrix i j) ∧
      (∀ n, Set.range (e n) = C n) ∧ Set.range eStarVec = Cstar ∧
      StrictAnti (fun n => D (E n)) ∧ StrictAnti (fun n => D' (E n)) ∧
      Filter.Tendsto (fun n => (E n).embed) Filter.atTop (nhds eStar.embed) ∧
      Filter.Tendsto (fun n => D (E n)) Filter.atTop (nhds (sInf (Set.range D))) ∧
      Filter.Tendsto (fun n => D' (E n)) Filter.atTop (nhds (sInf (Set.range D'))) ∧
      sInf (Set.range D) ≠ sInf (Set.range D') ∧
      ¬ Filter.Tendsto (fun n => |D (E n) - D' (E n)|) Filter.atTop (nhds 0) := by
  let D : WordEmb.{0} (Fin 2) → ℝ := fun w => 1 + dist (w.embed 0) (w.embed 1)
  let D' : WordEmb.{0} (Fin 2) → ℝ := fun w => D w + 1
  let P := toProbMatrix unif2 unif2_stochastic
  let C : ℕ → Set ℝ := fun n => {0, 1 / ((n : ℝ) + 1)}
  have hC : ∀ n, (C n).Finite := fun n => (Set.finite_singleton _).insert 0
  let e : ℕ → Fin 2 → ℝ := fun n => ![0, 1 / ((n : ℝ) + 1)]
  let Cstar : Set ℝ := {0}
  have hCstar : Cstar.Finite := Set.finite_singleton 0
  let eStarVec : Fin 2 → ℝ := ![0, 0]
  refine ⟨D, D', P, C, hC, e, fun n i => by fin_cases i <;> simp [e, C], Cstar, hCstar,
    eStarVec, fun i => by fin_cases i <;> simp [eStarVec, Cstar], ?_⟩
  intro E eStar
  have hDE (n : ℕ) : D (E n) = 1 + 1 / ((n : ℝ) + 1) := by
    simp [D, E, e, Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hDE' (n : ℕ) : D' (E n) = 2 + 1 / ((n : ℝ) + 1) := by dsimp [D']; rw [hDE n]; ring
  have hanti : StrictAnti fun n : ℕ => 1 / ((n : ℝ) + 1) := fun m n hmn =>
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  have hBdd : BddBelow (Set.range D) := ⟨1, by
    rintro _ ⟨w, rfl⟩; dsimp [D]; linarith [dist_nonneg (x := w.embed 0) (y := w.embed 1)]⟩
  have hBdd' : BddBelow (Set.range D') := ⟨2, by
    rintro _ ⟨w, rfl⟩; dsimp [D', D]; linarith [dist_nonneg (x := w.embed 0) (y := w.embed 1)]⟩
  have hsInf : sInf (Set.range D) = 1 := le_antisymm
    ((csInf_le hBdd ⟨eStar, rfl⟩).trans_eq (by simp [D, eStar, eStarVec]))
    (le_csInf ⟨D eStar, eStar, rfl⟩ <| by
      rintro _ ⟨w, rfl⟩; dsimp [D]; linarith [dist_nonneg (x := w.embed 0) (y := w.embed 1)])
  have hsInf' : sInf (Set.range D') = 2 := le_antisymm
    ((csInf_le hBdd' ⟨eStar, rfl⟩).trans_eq (by simp [D', D, eStar, eStarVec]; ring))
    (le_csInf ⟨D' eStar, eStar, rfl⟩ <| by
      rintro _ ⟨w, rfl⟩; dsimp [D', D]; linarith [dist_nonneg (x := w.embed 0) (y := w.embed 1)])
  refine ⟨fun w => ⟨by dsimp [D]; positivity, by dsimp [D', D]; positivity⟩, hBdd, hBdd',
    isMinOn_iff.mpr fun w _ => by dsimp [D, eStar, eStarVec]; simp,
    isMinOn_iff.mpr fun w _ => by dsimp [D', D, eStar, eStarVec]; simp,
    fun w => by
      simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
        forall_true_left, D']
      exact ⟨fun h w' => by linarith [h w'], fun h w' => by linarith [h w']⟩,
    by simpa [P] using unif2_stochastic, fun _ _ => by norm_num [P, unif2],
    fun n => by
      ext x; simp only [e, C, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
    by ext x; simp [eStarVec, Cstar],
    fun m n h => by change D (E n) < D (E m); rw [hDE n, hDE m]; linarith [hanti h],
    fun m n h => by change D' (E n) < D' (E m); rw [hDE' n, hDE' m]; linarith [hanti h],
    tendsto_pi_nhds.mpr fun i => by
      fin_cases i
      · simp [E, eStar, e, eStarVec]
      · dsimp only [E, eStar, e, eStarVec]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact tendsto_one_div_add_atTop_nhds_zero_nat,
    (by
      rw [hsInf]; simp_rw [hDE]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat),
    (by
      rw [hsInf']; simp_rw [hDE']
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat),
    by rw [hsInf, hsInf']; norm_num, fun h => by simp [D'] at h⟩

/-- Explicit symmetric positive co-occurrence matrix `X` (`3 × 3`) whose normalized matrix `P` and
monotone weight `W_{ij} = min (X_{ij} / 10) 1` refute `thm:main` (GloVe vs MDS), `Remark 4.13`,
and `cor:biasred` (GloVe). -/
noncomputable def counterGloveX : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => match i, j with
  | 0, 0 => 1 | 0, 1 => 10 | 0, 2 => 2 | 1, 0 => 10 | 1, 1 => 200 | 1, 2 => 1
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 8
/-- Monotone clamped co-occurrence weight function `f(x) = min (x / 10) 1` (`Remark 4.13`). -/
noncomputable def counterGloveWeightFn (x : ℝ) : ℝ := min (x / 10) 1
/-- Normalized row-stochastic probability matrix `P_{ij} = X_{ij} / ∑_k X_{ik}` (`eq:EndoGV`). -/
noncomputable def counterGloveP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => counterGloveX i j / ∑ k : Fin 3, counterGloveX i k
/-- Co-occurrence-linked positive weights `W_{ij} = counterGloveWeightFn (X_{ij})` (`eq:DivGL`). -/
noncomputable def counterGloveW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => counterGloveWeightFn (counterGloveX i j)
lemma counterGloveWeightFn_mono : Monotone counterGloveWeightFn :=
  fun _ _ h => min_le_min (div_le_div_of_nonneg_right h (by norm_num)) le_rfl
lemma counterGloveP_eq_normalize (i j : Fin 3) :
    counterGloveP i j = counterGloveX i j / ∑ k : Fin 3, counterGloveX i k := by rfl
lemma counterGloveW_eq (i j : Fin 3) :
    counterGloveW i j = counterGloveWeightFn (counterGloveX i j) := by rfl
private lemma counterGloveX_pos (i j : Fin 3) : 0 < counterGloveX i j := by
  fin_cases i <;> fin_cases j <;> norm_num [counterGloveX]
private lemma counterGloveX_rowSum (i : Fin 3) :
    ∑ k : Fin 3, counterGloveX i k = ![13, 211, 11] i := by
  fin_cases i <;> simp [Fin.sum_univ_three, counterGloveX] <;> norm_num
lemma counterGloveP_stochastic : IsRectRowStochastic counterGloveP :=
  (isRectRowStochastic_iff _).mpr ⟨fun i j => div_nonneg (counterGloveX_pos i j).le
    (Finset.sum_nonneg fun k _ => (counterGloveX_pos i k).le), fun i => by
    simp only [counterGloveP, Matrix.of_apply, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun k _ => counterGloveX_pos i k) Finset.univ_nonempty).ne'⟩
lemma counterGloveP_pos (i j : Fin 3) : 0 < counterGloveP i j := by
  rw [counterGloveP_eq_normalize, counterGloveX_rowSum]
  fin_cases i <;> fin_cases j <;> norm_num [counterGloveX]
lemma counterGloveW_pos (i j : Fin 3) : 0 < counterGloveW i j := by
  rw [counterGloveW_eq, counterGloveWeightFn]
  fin_cases i <;> fin_cases j <;> norm_num [counterGloveX]
private lemma counterGlove_distSq_01 : gloveDistSq counterGloveP 0 1 = Real.log 2 := by
  rw [gloveDistSq_apply, counterGloveP_eq_normalize, counterGloveP_eq_normalize,
    counterGloveP_eq_normalize, counterGloveP_eq_normalize, counterGloveX_rowSum,
    counterGloveX_rowSum]
  norm_num [counterGloveX]
private lemma counterGlove_distSq_02 : gloveDistSq counterGloveP 0 2 = Real.log 2 := by
  rw [gloveDistSq_apply, counterGloveP_eq_normalize, counterGloveP_eq_normalize,
    counterGloveP_eq_normalize, counterGloveP_eq_normalize, counterGloveX_rowSum,
    counterGloveX_rowSum]
  norm_num [counterGloveX]
private lemma counterGlove_distSq_12 : gloveDistSq counterGloveP 1 2 = Real.log 1600 := by
  rw [gloveDistSq_apply, counterGloveP_eq_normalize, counterGloveP_eq_normalize,
    counterGloveP_eq_normalize, counterGloveP_eq_normalize, counterGloveX_rowSum,
    counterGloveX_rowSum]
  norm_num [counterGloveX]
private lemma counterGlove_dist_02_eq : gloveDist counterGloveP 0 2 = gloveDist counterGloveP 0 1 :=
  by rw [gloveDist_apply, gloveDist_apply, counterGlove_distSq_02, counterGlove_distSq_01]
private lemma counterGlove_dist_01_pos : 0 < gloveDist counterGloveP 0 1 := by
  rw [gloveDist_apply, counterGlove_distSq_01]; exact Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
private lemma counterGlove_two_dist_01_lt_12 :
    2 * gloveDist counterGloveP 0 1 < gloveDist counterGloveP 1 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 (gloveDist_nonneg counterGloveP 1 2) ?_
  rw [mul_pow, gloveDist_apply, gloveDist_apply,
    Real.sq_sqrt (counterGlove_distSq_01 ▸ Real.log_nonneg (by norm_num)),
    Real.sq_sqrt (counterGlove_distSq_12 ▸ Real.log_nonneg (by norm_num)),
    counterGlove_distSq_01, counterGlove_distSq_12,
    show (2 : ℝ) ^ 2 = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
  exact Real.log_lt_log (by norm_num) (by norm_num)
private lemma sym_gloveLoss_fin3 {E : Type*} [PseudoMetricSpace E]
    (W d : Matrix (Fin 3) (Fin 3) ℝ) (hd : ∀ i, d i i = 0) (hds : ∀ i j, d j i = d i j)
    (hWs : ∀ i j, W j i = W i j) (v : Fin 3 → E) :
    gloveLoss W d v = 2 * (W 0 1 * (d 0 1 - dist (v 0) (v 1)) ^ 2 +
      W 0 2 * (d 0 2 - dist (v 0) (v 2)) ^ 2 + W 1 2 * (d 1 2 - dist (v 1) (v 2)) ^ 2) := by
  rw [gloveLoss_def, Fin.sum_univ_three]; simp only [Fin.sum_univ_three, hd 0, hd 1, hd 2,
    hds 0 1, hds 0 2, hds 1 2, hWs 0 1, hWs 0 2, hWs 1 2, dist_self, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add,
    dist_comm (v 1) (v 0), dist_comm (v 2) (v 0), dist_comm (v 2) (v 1)]; ring
private lemma counterGlove_mdsStressSq_formula {E : Type*} [PseudoMetricSpace E] (v : Fin 3 → E) :
    mdsStressSq (gloveDist counterGloveP) v = 2 * ((gloveDist counterGloveP 0 1 -
      dist (v 0) (v 1)) ^ 2 + (gloveDist counterGloveP 0 1 - dist (v 0) (v 2)) ^ 2 +
      (gloveDist counterGloveP 1 2 - dist (v 1) (v 2)) ^ 2) := by
  rw [mdsStressSq_eq_gloveLoss_one, sym_gloveLoss_fin3 _ _ (fun i => gloveDist_self _
    (counterGloveP_pos i i).ne') (fun i j => gloveDist_symm _ j i) (fun _ _ => rfl)]
  simp only [Matrix.of_apply, one_mul, counterGlove_dist_02_eq]
private lemma counterGlove_gloveLoss_formula {E : Type*} [PseudoMetricSpace E] (v : Fin 3 → E) :
    gloveLoss counterGloveW (gloveDist counterGloveP) v =
      2 * ((gloveDist counterGloveP 0 1 - dist (v 0) (v 1)) ^ 2 +
        (1 / 5) * (gloveDist counterGloveP 0 1 - dist (v 0) (v 2)) ^ 2 +
        (1 / 10) * (gloveDist counterGloveP 1 2 - dist (v 1) (v 2)) ^ 2) := by
  have hW01 : counterGloveW 0 1 = 1 := by
    rw [counterGloveW_eq, counterGloveWeightFn]; norm_num [counterGloveX]
  have hW02 : counterGloveW 0 2 = 1 / 5 := by
    rw [counterGloveW_eq, counterGloveWeightFn]; norm_num [counterGloveX]
  have hW12 : counterGloveW 1 2 = 1 / 10 := by
    rw [counterGloveW_eq, counterGloveWeightFn]; norm_num [counterGloveX]
  rw [sym_gloveLoss_fin3 _ _ (fun i => gloveDist_self _ (counterGloveP_pos i i).ne')
    (fun i j => gloveDist_symm _ j i)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl), hW01, hW02, hW12, counterGlove_dist_02_eq]
  ring
private lemma dist_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e₀ : E} (he₀ : ‖e₀‖ = 1) (c₁ c₂ : ℝ) : dist (c₁ • e₀) (c₂ • e₀) = |c₁ - c₂| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
private lemma counterGlove_mds_attained_along_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    let s := (gloveDist counterGloveP 0 1 + gloveDist counterGloveP 1 2) / 3
    mdsStressSq (gloveDist counterGloveP) ![0, (-s) • e₀, s • e₀] = 2 * (2 * gloveDist
      counterGloveP 0 1 ^ 2 + gloveDist counterGloveP 1 2 ^ 2 -
        2 * (gloveDist counterGloveP 0 1 + gloveDist counterGloveP 1 2) ^ 2 / 3) := by
  intro s; have hs : 0 < s := by
    dsimp [s]; linarith [counterGlove_dist_01_pos, counterGlove_two_dist_01_lt_12]
  rw [counterGlove_mdsStressSq_formula]
  change 2 * ((_ - dist (0 : E) ((-s) • e₀)) ^ 2 + (_ - dist (0 : E) (s • e₀)) ^ 2 +
    (_ - dist ((-s) • e₀) (s • e₀)) ^ 2) = _
  simp only [dist_zero_left, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hs]
  rw [dist_smul_unit he₀, show -s - s = -(2 * s) by ring, abs_neg, abs_of_pos (by linarith)]
  dsimp [s]; ring
private lemma counterGlove_mds_lb {E : Type*} [PseudoMetricSpace E] (v : Fin 3 → E) :
    let a := gloveDist counterGloveP 0 1; let b := gloveDist counterGloveP 1 2
    let m := 2 * (2 * a ^ 2 + b ^ 2 - 2 * (a + b) ^ 2 / 3)
    m ≤ mdsStressSq (gloveDist counterGloveP) v ∧
      (mdsStressSq (gloveDist counterGloveP) v ≤ m → dist (v 0) (v 1) = dist (v 0) (v 2)) := by
  intro a b m; set x := dist (v 0) (v 1); set y := dist (v 0) (v 2); set z := dist (v 1) (v 2)
  have hab : 2 * a < b := counterGlove_two_dist_01_lt_12
  have htri : z ≤ x + y := by
    simpa [x, y, z, dist_comm (v 1) (v 0)] using dist_triangle (v 1) (v 0) (v 2)
  rw [counterGlove_mdsStressSq_formula]; change m ≤ 2 * ((a - x) ^ 2 + (a - y) ^ 2 +
    (b - z) ^ 2) ∧ (2 * ((a - x) ^ 2 + (a - y) ^ 2 + (b - z) ^ 2) ≤ m → x = y)
  by_cases hxy : x + y ≤ b
  · have hbz : (b - (x + y)) ^ 2 ≤ (b - z) ^ 2 := by nlinarith
    refine ⟨by dsimp [m]; nlinarith [sq_nonneg (x + y - 2 * (a + b) / 3), sq_nonneg (x - y)],
      fun hle => sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by
        dsimp [m] at hle; nlinarith [sq_nonneg (x + y - 2 * (a + b) / 3)]) (sq_nonneg _)))⟩
  · have hsq : (b / 2 - a) ^ 2 < ((x + y) / 2 - a) ^ 2 := by nlinarith [lt_of_not_ge hxy]
    have hlt : m < 2 * ((a - x) ^ 2 + (a - y) ^ 2 + (b - z) ^ 2) := by
      dsimp [m]; nlinarith [sq_pos_of_pos (sub_pos.mpr hab), sq_nonneg (x - y), sq_nonneg (b - z)]
    exact ⟨hlt.le, fun hle => absurd hle hlt.not_ge⟩
private lemma counterGlove_strict_improvement {d : ℕ} (hd : 0 < d) :
    ∃ v_w : Fin 3 → EuclideanSpace ℝ (Fin d), ∀ (E : Type*) [PseudoMetricSpace E] (v : Fin 3 → E),
      dist (v 0) (v 1) = dist (v 0) (v 2) →
      gloveLoss counterGloveW (gloveDist counterGloveP) v_w <
        gloveLoss counterGloveW (gloveDist counterGloveP) v := by
  set a := gloveDist counterGloveP 0 1; set b := gloveDist counterGloveP 1 2
  have ha : 0 < a := counterGlove_dist_01_pos
  have hab : 2 * a < b := counterGlove_two_dist_01_lt_12
  let y_w := (a + b) / 3
  have hyw : 0 < y_w := by dsimp [y_w]; linarith
  let e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one ⟨0, hd⟩
  let v_w : Fin 3 → EuclideanSpace ℝ (Fin d) := ![0, (-a) • e₀, y_w • e₀]
  have hval_w : gloveLoss counterGloveW (gloveDist counterGloveP) v_w =
      2 * (1 / 15) * (b - 2 * a) ^ 2 := by
    rw [counterGlove_gloveLoss_formula]
    change 2 * ((a - dist (0 : EuclideanSpace ℝ (Fin d)) ((-a) • e₀)) ^ 2 +
      (1 / 5) * (a - dist (0 : EuclideanSpace ℝ (Fin d)) (y_w • e₀)) ^ 2 +
      (1 / 10) * (b - dist ((-a) • e₀) (y_w • e₀)) ^ 2) = _
    simp only [dist_zero_left, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ha,
      abs_of_pos hyw]
    rw [dist_smul_unit he₀, show -a - y_w = -(a + y_w) by ring, abs_neg,
      abs_of_pos (by linarith)]
    dsimp [y_w]; ring
  refine ⟨v_w, fun E _ v heq => ?_⟩; rw [hval_w, counterGlove_gloveLoss_formula]
  set x := dist (v 0) (v 1); set z := dist (v 1) (v 2)
  have htri : z ≤ 2 * x := by
    linarith [dist_triangle (v 1) (v 0) (v 2), dist_comm (v 1) (v 0), heq]
  rw [← heq]; change _ < 2 * ((a - x) ^ 2 + (1 / 5) * (a - x) ^ 2 + (1 / 10) * (b - z) ^ 2)
  have hlb : (3 / 40) * (b - 2 * a) ^ 2 ≤
      (a - x) ^ 2 + (1 / 5) * (a - x) ^ 2 + (1 / 10) * (b - z) ^ 2 := by
    by_cases hx : 2 * x ≤ b
    · have hbz : (b - 2 * x) ^ 2 ≤ (b - z) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x - a - (b - 2 * a) / 8)]
    · have hlt : b / 2 - a < x - a := by linarith
      have hsq : (b / 2 - a) ^ 2 ≤ (x - a) ^ 2 := by nlinarith [sub_pos.mpr hab]
      nlinarith [sq_nonneg (b - z)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
private lemma twoThirds_stochastic :
    IsRectRowStochastic (![![1 / 3, 2 / 3], ![2 / 3, 1 / 3]] : Matrix (Fin 2) (Fin 2) ℝ) :=
  (isRectRowStochastic_iff _).mpr ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    fun i => by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩

/-- Disproof 1 of Theorem 4.12 (`thm:main`): a valid `2 × 2` row-stochastic matrix can yield a
strictly negative `gloveDistSq`, which cannot equal any real square `d ^ 2`. -/
theorem disproof_glove_distSq_neg :
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 3, 2 / 3], ![2 / 3, 1 / 3]]
    IsRectRowStochastic P ∧ gloveDistSq P 0 1 < 0 ∧ ¬ ∃ d : ℝ, d ^ 2 = gloveDistSq P 0 1 := by
  intro P; have h01 : gloveDistSq P 0 1 = Real.log (1 / 4) := by
    rw [gloveDistSq_apply, show (P 0 0 * P 1 1) / (P 0 1 * P 1 0) = 1 / 4 by norm_num [P]]
  rw [h01]; exact ⟨twoThirds_stochastic, Real.log_neg (by norm_num) (by norm_num), fun ⟨d, hd⟩ =>
    by linarith [sq_nonneg d, Real.log_neg (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)]⟩

/-- Disproof 2 of Theorem 4.12 (`thm:main`): whenever a row-stochastic matrix has diagonal entry
`0 < P i i < 1`, `⟪v i, v i⟫_ℝ = log(P i i)` is impossible in any inner product space. -/
theorem disproof_glove_unbiased_diagonal {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Matrix V V ℝ} {i : V} (hpos : 0 < P i i) (hlt : P i i < 1) :
    ¬ ∃ v : V → E, ⟪v i, v i⟫_ℝ = Real.log (P i i) := by
  rintro ⟨v, hv⟩; linarith [real_inner_self_nonneg (x := v i), Real.log_neg hpos hlt]

/-- Disproof 3 of Theorem 4.12 (`thm:main`) & Remark 4.13 (GloVe vs MDS): from the positive
symmetric co-occurrence matrix `counterGloveX`, normalized matrix `counterGloveP` (`eq:EndoGV`),
and monotone weights `counterGloveW = counterGloveWeightFn ∘ counterGloveX` (`eq:DivGL`), every
global minimizer of unweighted MDS stress in any nontrivial normed space satisfies `dist (v 0)
(v 1) = dist (v 0) (v 2)`, whereas no such point can globally minimize `gloveLoss counterGloveW`.
-/
theorem disproof_thm_main_glove_vs_mds :
    Monotone counterGloveWeightFn ∧
    (∀ i j, 0 < counterGloveX i j) ∧
    (∀ i j, counterGloveP i j = counterGloveX i j / ∑ k : Fin 3, counterGloveX i k) ∧
    (∀ i j, counterGloveW i j = counterGloveWeightFn (counterGloveX i j)) ∧
    IsRectRowStochastic counterGloveP ∧ (∀ i j, 0 < counterGloveP i j) ∧
    (∀ i j, 0 < counterGloveW i j) ∧ (∀ i j, i ≠ j → 0 < gloveDistSq counterGloveP i j) ∧
    2 * gloveDist counterGloveP 0 1 < gloveDist counterGloveP 1 2 ∧
    (∀ {d : ℕ}, 0 < d → ∃ v_mds : Fin 3 → EuclideanSpace ℝ (Fin d),
      IsMinOn (mdsStressSq (gloveDist counterGloveP)) Set.univ v_mds) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (v : Fin 3 → E),
      IsMinOn (mdsStressSq (gloveDist counterGloveP)) Set.univ v →
      dist (v 0) (v 1) = dist (v 0) (v 2)) ∧
    (∀ {d : ℕ}, 0 < d → ∃ v_w : Fin 3 → EuclideanSpace ℝ (Fin d),
      ∀ (E : Type*) [PseudoMetricSpace E] (v : Fin 3 → E), dist (v 0) (v 1) = dist (v 0) (v 2) →
        gloveLoss counterGloveW (gloveDist counterGloveP) v_w <
          gloveLoss counterGloveW (gloveDist counterGloveP) v) := by
  set s := (gloveDist counterGloveP 0 1 + gloveDist counterGloveP 1 2) / 3
  refine ⟨counterGloveWeightFn_mono, counterGloveX_pos, counterGloveP_eq_normalize,
    counterGloveW_eq, counterGloveP_stochastic, counterGloveP_pos, counterGloveW_pos,
    fun i j hij => by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 => rw [counterGlove_distSq_01]; exact Real.log_pos (by norm_num)
      | 0, 2 => rw [counterGlove_distSq_02]; exact Real.log_pos (by norm_num)
      | 1, 2 => rw [counterGlove_distSq_12]; exact Real.log_pos (by norm_num)
      | 1, 0 =>
        rw [gloveDistSq_symm counterGloveP 1 0, counterGlove_distSq_01]
        exact Real.log_pos (by norm_num)
      | 2, 0 =>
        rw [gloveDistSq_symm counterGloveP 2 0, counterGlove_distSq_02]
        exact Real.log_pos (by norm_num)
      | 2, 1 =>
        rw [gloveDistSq_symm counterGloveP 2 1, counterGlove_distSq_12]
        exact Real.log_pos (by norm_num),
    counterGlove_two_dist_01_lt_12, ?_, ?_, fun hd => counterGlove_strict_improvement hd⟩
  · intro d hd; let e₀ := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one ⟨0, hd⟩
    refine ⟨![0, (-s) • e₀, s • e₀], isMinOn_iff.mpr fun v _ => ?_⟩
    rw [counterGlove_mds_attained_along_unit he₀]; exact (counterGlove_mds_lb v).1
  · intro E _ _ _ v hv; rcases exists_ne (0 : E) with ⟨x₀, hx₀⟩
    have he₀ : ‖‖x₀‖⁻¹ • x₀‖ = 1 := norm_smul_inv_norm hx₀
    have hle := (isMinOn_iff.mp hv) ![0, (-s) • (‖x₀‖⁻¹ • x₀), s • (‖x₀‖⁻¹ • x₀)] (Set.mem_univ _)
    rw [counterGlove_mds_attained_along_unit he₀] at hle; exact (counterGlove_mds_lb v).2 hle

/-- Disproof 4 of Theorem 4.12 (`thm:main`, Word2Vec vs MDS): for `Q = w2vSoftmaxMatrix ![1, 0]`,
`![1, 0]` minimizes both Word2Vec cross-entropy and MDS stress, whereas the shifted embedding
`![2, 1]` globally minimizes MDS stress (`= 0`) yet fails to minimize Word2Vec cross-entropy. -/
theorem disproof_thm_main_word2vec_vs_mds :
    let v₀ : Fin 2 → ℝ := ![1, 0]; let Q := w2vSoftmaxMatrix v₀; let v₁ : Fin 2 → ℝ := ![2, 1]
    IsRectRowStochastic Q ∧ (∀ i j, 0 < Q i j) ∧ gloveDist Q 0 1 = 1 ∧
      IsMinOn (w2vCrossEntropy Q) Set.univ v₀ ∧ IsMinOn (mdsStress (gloveDist Q)) Set.univ v₀ ∧
      IsMinOn (mdsStress (gloveDist Q)) Set.univ v₁ ∧ rowEntropy Q < w2vCrossEntropy Q v₁ ∧
      ¬ IsMinOn (w2vCrossEntropy Q) Set.univ v₁ := by
  intro v₀ Q v₁
  have hQ := isRectRowStochastic_w2vSoftmaxMatrix v₀; have hQ_pos := w2vSoftmaxMatrix_pos v₀
  have hd01 : gloveDist Q 0 1 = 1 := by
    rw [gloveDist_apply, softmax_log_ratio_eq_dist_sq v₀ 0 1]; simp [v₀]
  have hmds (v : Fin 2 → ℝ) (h01 : dist (v 0) (v 1) = 1) :
      IsMinOn (mdsStress (gloveDist Q)) Set.univ v := isMinOn_iff.mpr fun w _ => by
    rw [mdsStress_def, show mdsStressSq (gloveDist Q) v = 0 by simp [mdsStressSq_def,
      Fin.sum_univ_two, h01, dist_comm, hd01, gloveDist_symm, gloveDist_self Q (hQ_pos _ _).ne'],
      Real.sqrt_zero]; exact Real.sqrt_nonneg _
  have hne : w2vSoftmaxMatrix v₁ ≠ Q := fun heq => by
    have h00 := congr_fun (congr_fun heq 0) 0
    simp only [Q, w2vSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_two, v₀, v₁] at h00
    norm_num at h00; have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp h00
    have hexp12 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
    linarith [Real.exp_lt_exp.mpr (by norm_num : (3 : ℝ) < 4)]
  have hgt : rowEntropy Q < w2vCrossEntropy Q v₁ := lt_of_le_of_ne (w2vCrossEntropy_ge_entropy
    hQ v₁) (fun h => hne ((w2vCrossEntropy_eq_entropy_iff hQ v₁).mp h.symm))
  refine ⟨hQ, hQ_pos, hd01, w2v_realized_isMinOn v₀, hmds v₀ (by simp [v₀]),
    hmds v₁ (by simp [v₁, Real.dist_eq]; norm_num), hgt, fun hm => by
      linarith [(isMinOn_iff.mp hm) v₀ (Set.mem_univ _),
        (w2vCrossEntropy_eq_entropy_iff hQ v₀).mpr rfl]⟩

/-- Disproof of Remark 4.13 (Word2Vec weights): even for co-occurrence-linked monotone weights
`W_{ij} = f (X_{ij})` with `f x = min x 1` and `Q_{ij} = X_{ij} / ∑_k X_{ik}`, positive weights
strictly shift the global minimizer of `w2vWeightedCrossEntropy W Q` from `v₀` to `v₁`. -/
theorem disproof_remark_w2v_weights :
    let v₀ : Fin 2 → ℝ := ![1, 0]; let v₁ : Fin 2 → ℝ := ![Real.sqrt 2, 0]
    let Q := w2vSoftmaxMatrix v₀; let X := Q; let f : ℝ → ℝ := fun x => min x 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => f (X i j)
    Monotone f ∧ (∀ i j, 0 < X i j) ∧ (∀ i j, Q i j = X i j / ∑ k : Fin 2, X i k) ∧
      (∀ i j, W i j = f (X i j)) ∧ (∀ i j, 0 < W i j) ∧ IsMinOn (w2vCrossEntropy Q) Set.univ v₀ ∧
      w2vWeightedCrossEntropy W Q v₁ < w2vWeightedCrossEntropy W Q v₀ ∧
      ¬ IsMinOn (w2vWeightedCrossEntropy W Q) Set.univ v₀ := by
  intro v₀ v₁ Q X f W
  have hQ := isRectRowStochastic_w2vSoftmaxMatrix v₀
  have hQ_sum : ∀ i, ∑ k : Fin 2, Q i k = 1 := ((isRectRowStochastic_iff Q).mp hQ).2
  have hQ_pos := w2vSoftmaxMatrix_pos v₀
  have hW_eq : ∀ i j, W i j = Q i j := fun i j => min_eq_left
    (isRectRowStochastic_le_one hQ i j)
  have hS₁ := isRectRowStochastic_w2vSoftmaxMatrix v₁
  have hr₀ : 0 < (Real.exp 2 + 1) / (Real.exp 1 + 1) ^ 2 := by positivity
  have hr₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have hQ00 : Q 0 0 = Real.exp 1 / (Real.exp 1 + 1) := by
    simp [Q, w2vSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_two, v₀]
  have hQ01 : Q 0 1 = 1 / (Real.exp 1 + 1) := by
    simp [Q, w2vSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_two, v₀]
  have hQ10 : Q 1 0 = 1 / 2 := by
    simp [Q, w2vSoftmaxMatrix_apply, Finset.softmax_apply, v₀]
  have hQ11 : Q 1 1 = 1 / 2 := by
    simp [Q, w2vSoftmaxMatrix_apply, Finset.softmax_apply, v₀]
  have hS00 : w2vSoftmaxMatrix v₁ 0 0 = Real.exp 2 / (Real.exp 2 + 1) := by
    simp only [w2vSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_two, v₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inner_zero_right, Real.exp_zero]
  have hS01 : w2vSoftmaxMatrix v₁ 0 1 = 1 / (Real.exp 2 + 1) := by
    simp only [w2vSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_two, v₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inner_zero_right, Real.exp_zero]
  have hS10 : w2vSoftmaxMatrix v₁ 1 0 = 1 / 2 := by
    simp [w2vSoftmaxMatrix_apply, Finset.softmax_apply, v₁]
  have hS11 : w2vSoftmaxMatrix v₁ 1 1 = 1 / 2 := by
    simp [w2vSoftmaxMatrix_apply, Finset.softmax_apply, v₁]
  have hM00 : W 0 0 * Q 0 0 =
      ((Real.exp 2 + 1) / (Real.exp 1 + 1) ^ 2) * w2vSoftmaxMatrix v₁ 0 0 := by
    rw [hW_eq, hQ00, hS00]
    have hpow : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    field_simp; rw [hpow]
  have hM01 : W 0 1 * Q 0 1 =
      ((Real.exp 2 + 1) / (Real.exp 1 + 1) ^ 2) * w2vSoftmaxMatrix v₁ 0 1 := by
    rw [hW_eq, hQ01, hS01]; field_simp
  have hM10 : W 1 0 * Q 1 0 = (1 / 2) * w2vSoftmaxMatrix v₁ 1 0 := by
    rw [hW_eq, hQ10, hS10]
  have hM11 : W 1 1 * Q 1 1 = (1 / 2) * w2vSoftmaxMatrix v₁ 1 1 := by
    rw [hW_eq, hQ11, hS11]
  have hw_eq (v : Fin 2 → ℝ) : w2vWeightedCrossEntropy W Q v =
      ((Real.exp 2 + 1) / (Real.exp 1 + 1) ^ 2) *
        (-∑ j : Fin 2, w2vSoftmaxMatrix v₁ 0 j * Real.log (w2vSoftmaxMatrix v 0 j)) +
      (1 / 2) * (-∑ j : Fin 2, w2vSoftmaxMatrix v₁ 1 j * Real.log (w2vSoftmaxMatrix v 1 j)) := by
    simp only [w2vWeightedCrossEntropy_def, Fin.sum_univ_two, hM00, hM01, hM10, hM11]; ring
  have hrow_kl (i : Fin 2) (v : Fin 2 → ℝ) :
      -∑ j : Fin 2, w2vSoftmaxMatrix v₁ i j * Real.log (w2vSoftmaxMatrix v i j) =
        (-∑ j : Fin 2, w2vSoftmaxMatrix v₁ i j * Real.log (w2vSoftmaxMatrix v₁ i j)) +
          ∑ j : Fin 2, w2vSoftmaxMatrix v i j *
            InformationTheory.klFun (w2vSoftmaxMatrix v₁ i j / w2vSoftmaxMatrix v i j) := by
    have hkl := Finset.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun
      ((Finset.isSimplexWeightOn_iff).mpr
        ⟨fun j _ => ((isRectRowStochastic_iff _).mp hS₁).1 i j,
         ((isRectRowStochastic_iff _).mp hS₁).2 i⟩) (fun k => ⟪v i, v k⟫_ℝ)
    rw [neg_sum_mul_log_softmax (((isRectRowStochastic_iff _).mp hS₁).2 i) v i]
    simp_rw [w2vSoftmaxMatrix_apply] at hkl ⊢; linarith
  have hrow0_strict :
      -∑ j : Fin 2, w2vSoftmaxMatrix v₁ 0 j * Real.log (w2vSoftmaxMatrix v₁ 0 j) <
      -∑ j : Fin 2, w2vSoftmaxMatrix v₁ 0 j * Real.log (w2vSoftmaxMatrix v₀ 0 j) := by
    rw [hrow_kl 0 v₀]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w2vSoftmaxMatrix v₀ 0 j *
        InformationTheory.klFun (w2vSoftmaxMatrix v₁ 0 j / w2vSoftmaxMatrix v₀ 0 j) :=
      fun j _ => w2v_kl_nonneg hS₁ v₀ 0 j
    refine lt_add_of_pos_right _ (lt_of_le_of_ne (Finset.sum_nonneg hnn) fun heq => ?_)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp heq.symm 0 (Finset.mem_univ 0)
    rw [mul_eq_zero, or_iff_right (hQ_pos 0 0).ne',
      InformationTheory.klFun_eq_zero_iff (div_nonneg (w2vSoftmaxMatrix_nonneg v₁ 0 0)
        (hQ_pos 0 0).le), div_eq_one_iff_eq (hQ_pos 0 0).ne'] at h0
    rw [hS00, ← show Q 0 0 = w2vSoftmaxMatrix v₀ 0 0 from rfl, hQ00] at h0
    have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp h0
    have h1 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    have h12 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hrow1_le :
      -∑ j : Fin 2, w2vSoftmaxMatrix v₁ 1 j * Real.log (w2vSoftmaxMatrix v₁ 1 j) ≤
      -∑ j : Fin 2, w2vSoftmaxMatrix v₁ 1 j * Real.log (w2vSoftmaxMatrix v₀ 1 j) := by
    rw [hrow_kl 1 v₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => w2v_kl_nonneg hS₁ v₀ 1 j)
  have hlt : w2vWeightedCrossEntropy W Q v₁ < w2vWeightedCrossEntropy W Q v₀ := by
    rw [hw_eq v₁, hw_eq v₀]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hrow0_strict hr₀)
      (mul_le_mul_of_nonneg_left hrow1_le hr₁.le)
  refine ⟨fun _ _ h => min_le_min h le_rfl, hQ_pos, fun i j => by rw [hQ_sum i, div_one],
    fun _ _ => rfl, fun i j => by rw [hW_eq]; exact hQ_pos i j, w2v_realized_isMinOn v₀,
    hlt, fun hm => by linarith [(isMinOn_iff.mp hm) v₁ (Set.mem_univ _)]⟩

/-- Disproof 5 of Theorem 4.12 (`thm:main`): a valid `2 × 2` row-stochastic matrix need not be
in the image of `w2vSoftmaxMatrix` for any real inner product space `E`. -/
theorem disproof_word2vec_unrealizable :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 3, 2 / 3], ![2 / 3, 1 / 3]]
    IsRectRowStochastic Q ∧
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 2 → E),
        w2vSoftmaxMatrix v ≠ Q := by
  intro Q; refine ⟨twoThirds_stochastic, fun E _ _ v hv => ?_⟩
  have hsq : dist (v 0) (v 1) ^ 2 = gloveDistSq Q 0 1 := by rw [← hv, softmax_log_ratio_eq_dist_sq]
  rw [gloveDistSq_apply, show (Q 0 0 * Q 1 1) / (Q 0 1 * Q 1 0) = 1 / 4 by norm_num [Q]] at hsq
  linarith [sq_nonneg (dist (v 0) (v 1)),
    Real.log_neg (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)]
private lemma counterGlove_exists_min (d : ℕ) : ∃ v : Fin 3 → EuclideanSpace ℝ (Fin d),
    IsMinOn (gloveLoss counterGloveW (gloveDist counterGloveP)) Set.univ v := by
  let F := gloveLoss counterGloveW (gloveDist counterGloveP) (E := EuclideanSpace ℝ (Fin d))
  set a := gloveDist counterGloveP 0 1; set b := gloveDist counterGloveP 1 2
  let R := 5 * F 0 + a + b + 1
  have ha0 : 0 ≤ a := gloveDist_nonneg _ _ _; have hb0 : 0 ≤ b := gloveDist_nonneg _ _ _
  have hR0 : 0 ≤ R := by
    have h0 : 0 ≤ F 0 := by dsimp [F]; rw [counterGlove_gloveLoss_formula]; positivity
    dsimp [R]; linarith
  have hK : IsCompact ({v : Fin 3 → EuclideanSpace ℝ (Fin d) | v 1 = 0} ∩
      Set.pi Set.univ fun _ => Metric.closedBall 0 R) := (isCompact_univ_pi fun _ =>
    isCompact_closedBall 0 R).inter_left (isClosed_eq (continuous_apply 1) continuous_const)
  have hcont : Continuous F := by
    rw [show F = _ from funext fun v => gloveLoss_def _ _ v]; fun_prop
  rcases hK.exists_isMinOn ⟨0, rfl, fun _ _ => Metric.mem_closedBall_self hR0⟩
    hcont.continuousOn with ⟨v_min, _, hv_min⟩
  refine ⟨v_min, isMinOn_iff.mpr fun v _ => ?_⟩
  let v' : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i => v i - v 1
  have hv1 : v' 1 = 0 := sub_self (v 1)
  change F v_min ≤ F v; rw [← show F v' = F v by
    simp only [F, gloveLoss_def, v', dist_eq_norm, sub_sub_sub_cancel_right]]
  have hF0 : F v_min ≤ F 0 := hv_min ⟨rfl, fun _ _ => Metric.mem_closedBall_self hR0⟩
  have hge (c r : ℝ) (hc : c ≤ a + b) (hr : R < r) (hle : (1 / 5 : ℝ) * (c - r) ^ 2 ≤ F v') :
      F v_min ≤ F v' := hF0.trans (by dsimp [R] at hr; nlinarith)
  have hF_lb : (1 / 5 : ℝ) * (a - dist (v' 0) (v' 1)) ^ 2 ≤ F v' ∧
      (1 / 5 : ℝ) * (b - dist (v' 1) (v' 2)) ^ 2 ≤ F v' := by
    dsimp [F]; rw [counterGlove_gloveLoss_formula]
    exact ⟨by nlinarith [sq_nonneg (a - dist (v' 0) (v' 2)), sq_nonneg (b - dist (v' 1) (v' 2))],
      by nlinarith [sq_nonneg (a - dist (v' 0) (v' 1)), sq_nonneg (a - dist (v' 0) (v' 2))]⟩
  by_cases hv0 : R < ‖v' 0‖
  · exact hge a (dist (v' 0) (v' 1)) (by linarith) (by simpa [hv1] using hv0) hF_lb.1
  · by_cases hv2 : R < ‖v' 2‖
    · exact hge b (dist (v' 1) (v' 2)) (by linarith) (by simpa [hv1, dist_comm] using hv2) hF_lb.2
    · exact hv_min ⟨hv1, fun i _ => by fin_cases i <;> simp [Metric.mem_closedBall,
        dist_zero_right, hv1, hR0, not_lt.mp hv0, not_lt.mp hv2]⟩

/-- Disproof 1 of Corollary 4.17 (`cor:biasred`, GloVe): from the positive symmetric co-occurrence
matrix `counterGloveX` with `P_{ij} = X_{ij} / ∑_k X_{ik}` and monotone co-occurrence weights
`W_{ij} = counterGloveWeightFn (X_{ij})`, Eq. `eq:unbias` holds (`wordBias = 1`), a global
minimizer exists in every `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), and every global minimizer has
`dist (v 0) (v 1) ≠ dist (v 0) (v 2)`. -/
theorem disproof_cor_biasred_glove :
    Monotone counterGloveWeightFn ∧ (∀ i j, 0 < counterGloveX i j) ∧
    (∀ i j, counterGloveP i j = counterGloveX i j / ∑ k : Fin 3, counterGloveX i k) ∧
    (∀ i j, counterGloveW i j = counterGloveWeightFn (counterGloveX i j)) ∧
    IsRectRowStochastic counterGloveP ∧
    counterGloveP 1 1 / (counterGloveP 0 1 * counterGloveP 1 0) =
      counterGloveP 2 2 / (counterGloveP 0 2 * counterGloveP 2 0) ∧
    wordBias (gloveSimMatrix counterGloveP (fun i j => (counterGloveP_pos i j).ne')) 0 1 2 = 1 ∧
    (∀ {d : ℕ}, 0 < d → ∃ v : Fin 3 → EuclideanSpace ℝ (Fin d),
      IsMinOn (gloveLoss counterGloveW (gloveDist counterGloveP)) Set.univ v) ∧
    (∀ {d : ℕ}, 0 < d → ∀ v : Fin 3 → EuclideanSpace ℝ (Fin d),
      IsMinOn (gloveLoss counterGloveW (gloveDist counterGloveP)) Set.univ v →
      dist (v 0) (v 1) ≠ dist (v 0) (v 2)) := by
  have hunb : counterGloveP 1 1 / (counterGloveP 0 1 * counterGloveP 1 0) =
      counterGloveP 2 2 / (counterGloveP 0 2 * counterGloveP 2 0) := by
    simp only [counterGloveP_eq_normalize, counterGloveX_rowSum]
    norm_num [counterGloveX]
  have hbias : wordBias (gloveSimMatrix counterGloveP (fun i j => (counterGloveP_pos i j).ne'))
      0 1 2 = 1 := by
    rw [wordBias_def, gloveSimMatrix_apply, gloveSimMatrix_apply, div_eq_one_iff_eq (div_pos
      (mul_pos (counterGloveP_pos 0 0) (counterGloveP_pos 2 2)) (mul_pos (counterGloveP_pos 0 2)
      (counterGloveP_pos 2 0))).ne', mul_div_assoc, mul_div_assoc, hunb]
  refine ⟨counterGloveWeightFn_mono, counterGloveX_pos, counterGloveP_eq_normalize,
    counterGloveW_eq, counterGloveP_stochastic, hunb, hbias,
    fun {d} _ => counterGlove_exists_min d, fun {d} hd v hv heq => by
      rcases counterGlove_strict_improvement hd with ⟨v_w, hv_w⟩
      linarith [hv_w (EuclideanSpace ℝ (Fin d)) v heq, (isMinOn_iff.mp hv) v_w (Set.mem_univ _)]⟩

private noncomputable def counterW2VS : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
  match i, j with
  | 0, _ => 1 / 3 | 1, 0 => 1 / 7 | 1, 1 => 2 / 7 | 1, 2 => 4 / 7
  | 2, 0 => 1 / 21 | 2, 1 => 4 / 21 | 2, 2 => 16 / 21
private noncomputable def counterW2VT : ℝ := (-25 + 4 * Real.sqrt 85) / 105
/-- Explicit `3 × 3` positive row-stochastic matrix refuting `cor:biasred` for Word2Vec:
`Q = S + A` shares `w2vCrossEntropy` with the realizable matrix `S` while satisfying
`eq:unbias` with `dist (v* 0) (v* 1) ≠ dist (v* 0) (v* 2)` at every global minimizer. -/
noncomputable def counterW2VQ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => match i, j with
  | 0, 0 => 1 / 3 | 0, 1 => 1 / 3 + counterW2VT | 0, 2 => 1 / 3 - counterW2VT
  | 1, 0 => 1 / 7 - counterW2VT | 1, 1 => 2 / 7 | 1, 2 => 4 / 7 + counterW2VT
  | 2, 0 => 1 / 21 + counterW2VT | 2, 1 => 4 / 21 - counterW2VT | 2, 2 => 16 / 21
lemma counterW2VQ_pos (i j : Fin 3) : 0 < counterW2VQ i j := by
  have hlo : (9 : ℝ) < Real.sqrt 85 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 85 < 10 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;> dsimp [counterW2VQ, counterW2VT] <;> linarith
lemma counterW2VQ_stochastic : IsRectRowStochastic counterW2VQ :=
  (isRectRowStochastic_iff _).mpr ⟨fun i j => (counterW2VQ_pos i j).le,
    fun i => by fin_cases i <;> simp [Fin.sum_univ_three, counterW2VQ] <;> ring⟩
private lemma counterW2VS_stochastic : IsRectRowStochastic counterW2VS :=
  (isRectRowStochastic_iff _).mpr ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num
    [counterW2VS], fun i => by fin_cases i <;> simp [Fin.sum_univ_three, counterW2VS] <;> norm_num⟩
private lemma counterW2VQ_w2vCrossEntropy_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 3 → E) :
    w2vCrossEntropy counterW2VQ v = w2vCrossEntropy counterW2VS v := by
  have hr (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ i, ∑ j, M i j = 1) : w2vCrossEntropy M v =
      ∑ i, Finset.univ.logSumExp (fun k => ⟪v i, v k⟫_ℝ) - ∑ i, ∑ j, M i j * ⟪v i, v j⟫_ℝ := by
    rw [w2vCrossEntropy_def, ← Finset.sum_neg_distrib]
    simp_rw [neg_sum_mul_log_softmax (hM _) v, Finset.sum_sub_distrib]
  rw [hr _ ((isRectRowStochastic_iff _).mp counterW2VQ_stochastic).2,
    hr _ ((isRectRowStochastic_iff _).mp counterW2VS_stochastic).2]; congr 1
  simp only [Fin.sum_univ_three]; dsimp [counterW2VQ, counterW2VS]
  rw [real_inner_comm (v 1) (v 0), real_inner_comm (v 2) (v 0), real_inner_comm (v 2) (v 1)]; ring
private lemma counterW2V_min (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ∃ v_star : Fin 3 → E, w2vSoftmaxMatrix v_star = counterW2VS ∧
      IsMinOn (w2vCrossEntropy counterW2VQ) Set.univ v_star := by
  rcases exists_ne (0 : E) with ⟨x₀, hx₀⟩; set e₀ := ‖x₀‖⁻¹ • x₀
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hx₀
  let r := Real.sqrt (Real.log 2); let c : Fin 3 → ℕ := ![0, 1, 2]
  let v_star : Fin 3 → E := fun k => ((c k : ℝ) * r) • e₀
  have hdot (i j : Fin 3) : Real.exp ⟪v_star i, v_star j⟫_ℝ = (2 : ℝ) ^ (c i * c j) := by
    have hinn : ⟪v_star i, v_star j⟫_ℝ = ((c i * c j : ℕ) : ℝ) * r ^ 2 := by
      dsimp [v_star]; rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₀]; push_cast; ring
    rw [hinn, Real.sq_sqrt (Real.log_pos (by norm_num)).le, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  have hsm : w2vSoftmaxMatrix v_star = counterW2VS := by
    ext i j; rw [w2vSoftmaxMatrix_apply, Finset.softmax_apply, Fin.sum_univ_three]
    simp_rw [hdot]; fin_cases i <;> fin_cases j <;> norm_num [c, counterW2VS]
  exact ⟨v_star, hsm, isMinOn_iff.mpr fun v _ => by
    rw [counterW2VQ_w2vCrossEntropy_eq, counterW2VQ_w2vCrossEntropy_eq, ← hsm]
    exact isMinOn_iff.mp (w2v_realized_isMinOn v_star) v (Set.mem_univ _)⟩

/-- Disproof 2 of Corollary 4.17 (`cor:biasred`, Word2Vec): `counterW2VQ` is a strictly positive
row-stochastic matrix satisfying Eq. `eq:unbias` (word bias equals `1`), `w2vCrossEntropy
counterW2VQ` genuinely attains its global minimum in every nontrivial real inner product space,
and EVERY global minimizer satisfies `dist (v 0) (v 1) ≠ dist (v 0) (v 2)`. -/
theorem disproof_cor_biasred_w2v :
    IsRectRowStochastic counterW2VQ ∧ (∀ i j, 0 < counterW2VQ i j) ∧
    counterW2VQ 1 1 / (counterW2VQ 0 1 * counterW2VQ 1 0) =
      counterW2VQ 2 2 / (counterW2VQ 0 2 * counterW2VQ 2 0) ∧
    wordBias (gloveSimMatrix counterW2VQ (fun i j => (counterW2VQ_pos i j).ne')) 0 1 2 = 1 ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E],
      ∃ v : Fin 3 → E, IsMinOn (w2vCrossEntropy counterW2VQ) Set.univ v) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
      (v : Fin 3 → E), IsMinOn (w2vCrossEntropy counterW2VQ) Set.univ v →
      dist (v 0) (v 1) ≠ dist (v 0) (v 2)) := by
  have hunb : counterW2VQ 1 1 / (counterW2VQ 0 1 * counterW2VQ 1 0) =
      counterW2VQ 2 2 / (counterW2VQ 0 2 * counterW2VQ 2 0) := by
    rw [div_eq_div_iff (mul_pos (counterW2VQ_pos 0 1) (counterW2VQ_pos 1 0)).ne'
      (mul_pos (counterW2VQ_pos 0 2) (counterW2VQ_pos 2 0)).ne']
    dsimp [counterW2VQ, counterW2VT]
    linear_combination (32 / 46305 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 85)
  have hbias : wordBias (gloveSimMatrix counterW2VQ (fun i j => (counterW2VQ_pos i j).ne'))
      0 1 2 = 1 := by
    rw [wordBias_def, gloveSimMatrix_apply, gloveSimMatrix_apply, div_eq_one_iff_eq (div_pos
      (mul_pos (counterW2VQ_pos 0 0) (counterW2VQ_pos 2 2)) (mul_pos (counterW2VQ_pos 0 2)
      (counterW2VQ_pos 2 0))).ne', mul_div_assoc, mul_div_assoc, hunb]
  refine ⟨counterW2VQ_stochastic, counterW2VQ_pos, hunb, hbias,
    fun E _ _ _ => let ⟨v, _, hv⟩ := counterW2V_min E; ⟨v, hv⟩, fun E _ _ _ v hv heq => ?_⟩
  rcases counterW2V_min E with ⟨v_star, hsm_star, _⟩
  have hsm := (w2vCrossEntropy_eq_entropy_iff counterW2VS_stochastic v).mp <| le_antisymm (by
    have h1 := (isMinOn_iff.mp hv) v_star (Set.mem_univ _)
    rwa [counterW2VQ_w2vCrossEntropy_eq, counterW2VQ_w2vCrossEntropy_eq,
      (w2vCrossEntropy_eq_entropy_iff counterW2VS_stochastic v_star).mpr hsm_star] at h1)
    (w2vCrossEntropy_ge_entropy counterW2VS_stochastic v)
  have hsq_eq : gloveDistSq counterW2VS 0 1 = gloveDistSq counterW2VS 0 2 := by
    rw [← hsm, softmax_log_ratio_eq_dist_sq, softmax_log_ratio_eq_dist_sq, heq]
  rw [gloveDistSq_apply, gloveDistSq_apply] at hsq_eq; norm_num [counterW2VS] at hsq_eq
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 16)]

end Papers.arxiv_2508_20701
