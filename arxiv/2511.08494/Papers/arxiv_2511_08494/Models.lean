module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "First-Order Axiom Systems
   $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance
   and Angle Function Symbols for Quantitative Euclidean Geometry", arXiv:2511.08494 (v1),
   https://arxiv.org/abs/2511.08494v1, DOI: https://doi.org/10.3390/math13213462. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08494.Sentences
import all Papers.arxiv_2511_08494.Axioms
import Papers.arxiv_2511_08494.EdSoundTheorems
public import PaperLib.Geometry.Euclidean.EquilateralSet.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.StrictConvexSpace
import PaperLib.Geometry.Euclidean.EquilateralSet.UpperBound
import PaperLib.Geometry.Metric.BusemannSpace
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Real Coordinate, `l^4`, and General Normed Models of `E_d`, `E_d^n`, and `E_2`

This module constructs real-valued two-sorted `edLang`- and `edaLang`-structures `realEdStruct P`,
including the `n`-dimensional Euclidean models `edRealEucNStructure n`, the `l^4` models
`edRealL4NStructure n`, and the angle-augmented Euclidean plane `edRealEucWithAngle a`. It proves
that `realEdStruct P` satisfies `RCF1`–`RCF17`, that every nontrivial strictly convex real normed
space models `D1`–`D5`, that both `edRealEucNStructure n` and `edRealL4NStructure n` (`n ≥ 2`)
model `ednTheory n` (and hence `edTheory` for `n = 2`), that pseudometric spaces satisfy Theorem 8
(`thm8TriangleInequalitySentence`), that both `(ℝ², ‖·‖₂)` and `(ℝ², ‖·‖₄)` satisfy Theorem 4
(`thm4SimSssAaaSentence`), and that Euclidean space models Pythagoras (`thm7PythagorasSentence`),
five segments (`thm9FiveSegmentsSentence`), and Tarski's `tarskiTheory` (`T1`–`T11` in dimension 2).

## Main declarations

- `Papers.arxiv_2511_08494.realEdStruct`, `realEdMSStructure`, `realEdaMSStructure`: two-sorted
  real-number coordinate structures for `edLang` and `edaLang`.
- `Papers.arxiv_2511_08494.edRealEucNStructure`, `edRealEucStructure`, `edRealL4NStructure`,
  `edRealL4Structure`, `edRealEucWithAngle`: Euclidean and `l^4` models.
- `Papers.arxiv_2511_08494.rcf_models_real`, `normed_models_edBaseGeom`: `RCF1`–`RCF17` and
  `D1`–`D5` soundness.
- `Papers.arxiv_2511_08494.edRealEucNStructure_models_ednTheory`,
  `edRealEucStructure_models_edTheory`, `edRealL4NStructure_models_ednTheory`,
  `edRealL4Structure_models_edTheory`: full model proofs for `E_d^n` and `E_d`.
- `Papers.arxiv_2511_08494.realEd_models_thm8TriangleInequality`,
  `edRealEucStructure_models_thm4SimSssAaa`, `edRealL4Structure_models_thm4SimSssAaa`,
  `edRealEucStructure_models_thm7Pythagoras`, `edRealEucStructure_models_thm9FiveSegments`,
  `tarskiStructureOfEd_edRealEucStructure_models_tarskiTheory`: positive geometric theorems.
-/

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage RealInnerProductSpace ENNReal

section RealStructures

/-- Two-sorted carrier with point sort `P` and number sort `ℝ`. -/
public abbrev realEdStruct (P : Type) : GeomSort → Type
  | .point => P
  | .num => ℝ

/-- Constructs an `edLang`-structure on `realEdStruct P` from a distance function `d`. -/
@[expose, instance_reducible]
public def realEdMSStructure (P : Type) (d : P → P → ℝ) :
    edLang.MSStructure (realEdStruct P) where
  funMap
    | .d, x => d (x 0) (x 1)
    | .zero, _ => (0 : ℝ)
    | .one, _ => (1 : ℝ)
    | .add, x =>
      let a : ℝ := x 0
      let b : ℝ := x 1
      a + b
    | .mul, x =>
      let a : ℝ := x 0
      let b : ℝ := x 1
      a * b
  relMap
    | .lt => { x |
      let a : ℝ := x 0
      let b : ℝ := x 1
      a < b }

/-- Constructs an `edaLang`-structure on `realEdStruct P` from `d` and an angle map `a`. -/
@[expose, instance_reducible]
public def realEdaMSStructure (P : Type) (d : P → P → ℝ) (a : P → P → P → ℝ) :
    edaLang.MSStructure (realEdStruct P) where
  funMap
    | .d, x => d (x 0) (x 1)
    | .a, x => a (x 0) (x 1) (x 2)
    | .zero, _ => (0 : ℝ)
    | .one, _ => (1 : ℝ)
    | .add, x =>
      let u : ℝ := x 0
      let v : ℝ := x 1
      u + v
    | .mul, x =>
      let u : ℝ := x 0
      let v : ℝ := x 1
      u * v
  relMap
    | .lt => { x |
      let u : ℝ := x 0
      let v : ℝ := x 1
      u < v }

public lemma realEda_isExpansionOn (P : Type) (d : P → P → ℝ) (a : P → P → P → ℝ) :
    let := realEdMSStructure P d
    let := realEdaMSStructure P d a
    edToEda.IsExpansionOn (realEdStruct P) := by
  let := realEdMSStructure P d
  let := realEdaMSStructure P d a
  exact ⟨fun f _ ↦ by cases f <;> rfl, fun r ↦ by cases r; rfl⟩

@[simp] public theorem edToEda_reduct_realEdaMSStructure (P : Type) (d : P → P → ℝ)
    (a : P → P → P → ℝ) :
    @LHom.reduct _ _ _ edToEda (realEdStruct P) (realEdaMSStructure P d a) =
      realEdMSStructure P d := by
  have hfun :
      @MSStructure.funMap _ edLang (realEdStruct P)
          (@LHom.reduct _ _ _ edToEda (realEdStruct P) (realEdaMSStructure P d a)) =
        @MSStructure.funMap _ edLang (realEdStruct P) (realEdMSStructure P d) := by
    funext n σ s f x; cases f <;> rfl
  have hrel :
      @MSStructure.relMap _ edLang (realEdStruct P)
          (@LHom.reduct _ _ _ edToEda (realEdStruct P) (realEdaMSStructure P d a)) =
        @MSStructure.relMap _ edLang (realEdStruct P) (realEdMSStructure P d) := by
    funext n σ r; cases r; rfl
  cases hreduct : @LHom.reduct _ _ _ edToEda (realEdStruct P) (realEdaMSStructure P d a)
  cases hdef : realEdMSStructure P d
  rw [hreduct, hdef] at hfun hrel; congr

@[simp] public lemma realEd_geomDist (P : Type) (d : P → P → ℝ) (p q : P) :
    @geomDist (realEdStruct P) (realEdMSStructure P d) p q = d p q := rfl

@[simp] public lemma realEd_geomAdd (P : Type) (d : P → P → ℝ) (x y : ℝ) :
    @geomAdd (realEdStruct P) (realEdMSStructure P d) x y = x + y := rfl

@[simp] public lemma realEd_geomMul (P : Type) (d : P → P → ℝ) (x y : ℝ) :
    @geomMul (realEdStruct P) (realEdMSStructure P d) x y = x * y := rfl

@[simp] public lemma realEd_geomZero (P : Type) (d : P → P → ℝ) :
    @geomZero (realEdStruct P) (realEdMSStructure P d) = (0 : ℝ) := rfl

@[simp] public lemma realEd_geomOne (P : Type) (d : P → P → ℝ) :
    @geomOne (realEdStruct P) (realEdMSStructure P d) = (1 : ℝ) := rfl

@[simp] public lemma realEd_geomLt (P : Type) (d : P → P → ℝ) (x y : ℝ) :
    @geomLt (realEdStruct P) (realEdMSStructure P d) x y ↔ x < y := Iff.rfl

@[simp] public lemma realEd_geomLe (P : Type) (d : P → P → ℝ) (x y : ℝ) :
    @geomLe (realEdStruct P) (realEdMSStructure P d) x y ↔ x ≤ y := by
  let := realEdMSStructure P d
  change geomLt (M := realEdStruct P) x y ∨ x = y ↔ x ≤ y
  rw [realEd_geomLt, ← le_iff_lt_or_eq]

@[simp] public lemma realEd_geomBetween (P : Type) (d : P → P → ℝ) (a b c : P) :
    @geomBetween (realEdStruct P) (realEdMSStructure P d) a b c ↔
      d a c = d a b + d b c := by
  let := realEdMSStructure P d
  change geomDist (M := realEdStruct P) a c =
      geomAdd (M := realEdStruct P) (geomDist (M := realEdStruct P) a b)
        (geomDist (M := realEdStruct P) b c) ↔ d a c = d a b + d b c
  simp only [realEd_geomDist, realEd_geomAdd]

@[simp] public lemma realEd_geomNat (P : Type) (d : P → P → ℝ) :
    ∀ n : ℕ, @geomNat (realEdStruct P) (realEdMSStructure P d) n = (n : ℝ)
  | 0 => by
    let := realEdMSStructure P d
    change geomZero (M := realEdStruct P) = ((0 : ℕ) : ℝ); simp
  | 1 => by
    let := realEdMSStructure P d
    change geomOne (M := realEdStruct P) = ((1 : ℕ) : ℝ); simp
  | n + 2 => by
    let := realEdMSStructure P d
    change geomAdd (M := realEdStruct P) (geomNat (M := realEdStruct P) (n + 1))
        (geomOne (M := realEdStruct P)) = ((n + 2 : ℕ) : ℝ)
    rw [realEd_geomAdd, realEd_geomOne, realEd_geomNat P d (n + 1)]
    push_cast; ring

@[simp] public lemma realEda_geomAngle (P : Type) (d : P → P → ℝ) (a : P → P → P → ℝ)
    (p v q : P) :
    @geomAngle (realEdStruct P) (realEdaMSStructure P d a) p v q = a p v q := rfl

/-- Canonical `edLang`-structure on `realEdStruct P` induced by `[Dist P]`. -/
@[instance_reducible]
public noncomputable scoped instance instEdMSStructureRealEd {P : Type} [Dist P] :
    edLang.MSStructure (realEdStruct P) :=
  realEdMSStructure P dist

/-- `n`-dimensional Euclidean `edLang`-structure `(ℝ^n, ‖·‖_2)`. -/
public abbrev edRealEucNStructure (n : ℕ) : GeomSort → Type :=
  realEdStruct (EuclideanSpace ℝ (Fin n))

/-- Standard Euclidean plane `edLang`-structure `(ℝ^2, ‖·‖_2)`. -/
public abbrev edRealEucStructure : GeomSort → Type :=
  edRealEucNStructure 2

/-- `n`-dimensional `l^4` normed `edLang`-structure `(ℝ^n, ‖·‖_4)`. -/
public abbrev edRealL4NStructure (n : ℕ) : GeomSort → Type :=
  realEdStruct (PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ))

/-- Two-dimensional `l^4` plane `edLang`-structure `(ℝ^2, ‖·‖_4)`. -/
public abbrev edRealL4Structure : GeomSort → Type :=
  edRealL4NStructure 2

/-- Euclidean plane `edaLang`-structure equipped with an angle interpretation `a`. -/
@[expose] public def edRealEucWithAngle
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ) : GeomSort → Type :=
  let _ := a
  realEdStruct (EuclideanSpace ℝ (Fin 2))

/-- Canonical `edaLang`-structure on `edRealEucWithAngle a`. -/
@[instance_reducible]
public noncomputable scoped instance instEdaMSStructureEdRealEucWithAngle
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ) :
    edaLang.MSStructure (edRealEucWithAngle a) :=
  realEdaMSStructure (EuclideanSpace ℝ (Fin 2)) dist a

/-- Canonical `edLang`-reduct structure on `edRealEucWithAngle a`. -/
@[instance_reducible]
public noncomputable scoped instance instEdMSStructureEdRealEucWithAngle
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ) :
    edLang.MSStructure (edRealEucWithAngle a) :=
  realEdMSStructure (EuclideanSpace ℝ (Fin 2)) dist

public noncomputable scoped instance instIsExpansionOnEdRealEucWithAngle
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ) :
    edToEda.IsExpansionOn (edRealEucWithAngle a) :=
  realEda_isExpansionOn (EuclideanSpace ℝ (Fin 2)) dist a

@[simp] public lemma edToEda_reduct_edRealEucWithAngle
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ) :
    @LHom.reduct _ _ _ edToEda (edRealEucWithAngle a) _ =
      instEdMSStructureEdRealEucWithAngle a :=
  edToEda_reduct_realEdaMSStructure (EuclideanSpace ℝ (Fin 2)) dist a

end RealStructures

section RcfAndNormedBase

private lemma mem_rcfTheory_cases (φ : edLang.MSSentence) (hφ : φ ∈ rcfTheory) :
    (φ = rcf1Sentence ∨ φ = rcf2Sentence ∨ φ = rcf3Sentence ∨ φ = rcf4Sentence ∨
      φ = rcf5Sentence ∨ φ = rcf6Sentence ∨ φ = rcf7Sentence ∨ φ = rcf8Sentence ∨
      φ = rcf9Sentence ∨ φ = rcf10Sentence ∨ φ = rcf11Sentence ∨ φ = rcf12Sentence ∨
      φ = rcf13Sentence ∨ φ = rcf14Sentence ∨ φ = rcf15Sentence ∨ φ = rcf16Sentence) ∨
    ∃ (Γ : List GeomSort) (Φ Ψ : edLang.MSBoundedFormula (fun _ ↦ Empty) (.num :: Γ)),
      φ = rcf17Sentence Γ Φ Ψ := by
  have hmem : φ ∈ ({ rcf1Sentence, rcf2Sentence, rcf3Sentence, rcf4Sentence, rcf5Sentence,
      rcf6Sentence, rcf7Sentence, rcf8Sentence, rcf9Sentence, rcf10Sentence, rcf11Sentence,
      rcf12Sentence, rcf13Sentence, rcf14Sentence, rcf15Sentence, rcf16Sentence } :
      Set edLang.MSSentence) ∪
      { ψ | ∃ (Γ : List GeomSort) (Φ Ψ : edLang.MSBoundedFormula (fun _ ↦ Empty) (.num :: Γ)),
        ψ = rcf17Sentence Γ Φ Ψ } := hφ
  simpa only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    using hmem

/-- Every `realEdStruct P` models `RCF1`–`RCF17`. -/
public theorem rcf_models_real (P : Type) (d : P → P → ℝ) :
    @MSTheory.Models GeomSort edLang (realEdStruct P) (realEdMSStructure P d) rcfTheory := by
  let := realEdMSStructure P d
  intro φ hφ
  rcases mem_rcfTheory_cases φ hφ with h | ⟨Γ, Φ, Ψ, rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [realize_rcf1Sentence, realEd_geomAdd]; intro x y z; ring
    · simp only [realize_rcf2Sentence, realEd_geomAdd, realEd_geomZero]; intro x; ring
    · simp only [realize_rcf3Sentence, realEd_geomAdd, realEd_geomZero]
      intro x; exact ⟨-x, by ring⟩
    · simp only [realize_rcf4Sentence, realEd_geomAdd]; intro x y; ring
    · simp only [realize_rcf5Sentence, realEd_geomMul, realEd_geomOne]; intro x; ring
    · simp only [realize_rcf6Sentence, realEd_geomMul]; intro x y z; ring
    · simp only [realize_rcf7Sentence, realEd_geomMul]; intro x y; ring
    · simp only [realize_rcf8Sentence, realEd_geomMul, realEd_geomZero, realEd_geomOne]
      intro x; exact ⟨x⁻¹, fun hx ↦ mul_inv_cancel₀ hx⟩
    · simp only [realize_rcf9Sentence, realEd_geomMul, realEd_geomAdd]; intro x y z; ring
    · simp only [realize_rcf10Sentence, realEd_geomOne, realEd_geomZero]; norm_num
    · simp only [realize_rcf11Sentence, realEd_geomLt]; intro x; exact lt_irrefl x
    · simp only [realize_rcf12Sentence, realEd_geomLt]; intro x y; exact lt_asymm
    · simp only [realize_rcf13Sentence, realEd_geomLt]
      intro x y z hxy; exact lt_trans hxy.1 hxy.2
    · simp only [realize_rcf14Sentence, realEd_geomLt]; intro x y
      rcases lt_trichotomy x y with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · simp only [realize_rcf15Sentence, realEd_geomLt, realEd_geomAdd]
      intro x y z hyz; linarith
    · simp only [realize_rcf16Sentence, realEd_geomLt, realEd_geomZero, realEd_geomMul]
      intro x y hxy; exact mul_pos hxy.1 hxy.2
  · simp only [realize_rcf17Sentence, realEd_geomLt, realEd_geomLe]
    intro xs hcut
    let A : Set ℝ := { x : ℝ | Φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x xs) }
    let B : Set ℝ := { y : ℝ | Ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons y xs) }
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨y₀, hy₀⟩ := hB
        have hbdd : BddAbove A := ⟨y₀, fun x hx ↦ le_of_lt (hcut x y₀ hx hy₀)⟩
        exact ⟨sSup A, fun x y hx hy ↦ ⟨le_csSup hbdd hx,
          csSup_le hA fun a ha ↦ le_of_lt (hcut a y ha hy)⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hB
        refine ⟨0, fun x y _ hy ↦ False.elim ?_⟩
        have hyB : y ∈ B := hy; rw [hB] at hyB; exact hyB
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      refine ⟨0, fun x y hx _ ↦ False.elim ?_⟩
      have hxA : x ∈ A := hx; rw [hA] at hxA; exact hxA

private lemma mem_edBaseGeomTheory_cases (φ : edLang.MSSentence) (hφ : φ ∈ edBaseGeomTheory) :
    φ = d1Sentence ∨ φ = d2Sentence ∨ φ = d3Sentence ∨ φ = d4Sentence ∨ φ = d5Sentence := by
  have hmem : φ ∈ ({ d1Sentence, d2Sentence, d3Sentence, d4Sentence, d5Sentence } :
      Set edLang.MSSentence) := hφ
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

private lemma normed_models_d1 (E : Type) [PseudoMetricSpace E] :
    realEdStruct E ⊨ d1Sentence := by
  simp only [realize_d1Sentence, realEd_geomLe, realEd_geomZero, realEd_geomDist]
  intro a b; exact dist_nonneg

private lemma normed_models_d2 (E : Type) [MetricSpace E] :
    realEdStruct E ⊨ d2Sentence := by
  simp only [realize_d2Sentence, realEd_geomDist, realEd_geomZero]
  intro a b; exact dist_eq_zero

private lemma normed_models_d3 (E : Type) [PseudoMetricSpace E] :
    realEdStruct E ⊨ d3Sentence := by
  simp only [realize_d3Sentence, realEd_geomDist]
  intro a b; exact dist_comm a b

private lemma normed_models_d4 (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    realEdStruct E ⊨ d4Sentence := by
  simp only [realize_d4Sentence, realEd_geomLe, realEd_geomZero, realEd_geomBetween,
    realEd_geomDist]
  intro a b x hx
  by_cases hab : a = b
  · subst hab
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨a + (x / ‖v‖) • v, ?_, ?_⟩
    · simp [dist_self, norm_smul, Real.norm_of_nonneg hx,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    · simp [norm_smul, Real.norm_of_nonneg hx,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  · have hdab : 0 < dist a b := dist_pos.mpr hab
    let r : ℝ := 1 + x / dist a b
    let c : E := AffineMap.lineMap a b r
    have hr0 : 0 ≤ r := by positivity
    have hr1 : 0 ≤ r - 1 := by simp only [r, add_sub_cancel_left]; positivity
    have hdist_ac : dist a c = r * dist a b := by simp [c, Real.norm_of_nonneg hr0]
    have hdist_bc_x : dist b c = x := by
      have h1 : ‖1 - r‖ = r - 1 := by rw [← norm_neg, neg_sub, Real.norm_of_nonneg hr1]
      have hbc : dist b c = (r - 1) * dist a b := by simp [c, h1]
      rw [hbc]; simp only [r, add_sub_cancel_left, div_mul_cancel₀ _ hdab.ne']
    refine ⟨c, ?_, hdist_bc_x⟩
    rw [hdist_ac, hdist_bc_x]
    have h1 : r * dist a b = dist a b + x := by
      simp only [r, add_mul, one_mul, div_mul_cancel₀ _ hdab.ne']
    linarith

private lemma normed_models_d5 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] :
    realEdStruct E ⊨ d5Sentence := by
  simp only [realize_d5Sentence, realEd_geomBetween, realEd_geomMul, realEd_geomDist]
  intro a b c b' c' ⟨hb', hc', hratio⟩
  have hw_b : Wbtw ℝ a b' b := dist_add_dist_eq_iff.mp hb'.symm
  by_cases hab : a = b
  · subst hab
    have hb'a : b' = a := (wbtw_self_iff (R := ℝ)).mp hw_b
    subst hb'a; simp [dist_self]
  · have hdab_pos : 0 < dist a b := dist_pos.mpr hab
    let r : ℝ := dist a b' / dist a b
    have hr_ab : dist a b' = r * dist a b := by simp only [r, div_mul_cancel₀ _ hdab_pos.ne']
    have hr_bb' : dist b' b = (1 - r) * dist a b := by
      have h1 : dist b' b = dist a b - dist a b' := by linarith
      rw [h1, hr_ab]; ring
    have hb'_eq : b' = AffineMap.lineMap a b r :=
      eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hr_ab hr_bb'
    have hr_ac : dist a c' = r * dist a c := by
      have h1 : dist a c' * dist a b = (r * dist a c) * dist a b := by
        calc
          dist a c' * dist a b = dist a b' * dist a c := hratio.symm
          _ = (r * dist a b) * dist a c := by rw [hr_ab]
          _ = (r * dist a c) * dist a b := by ring
      exact mul_right_cancel₀ hdab_pos.ne' h1
    have hr_cc' : dist c' c = (1 - r) * dist a c := by
      have h1 : dist c' c = dist a c - dist a c' := by linarith
      rw [h1, hr_ac]; ring
    have hc'_eq : c' = AffineMap.lineMap a c r :=
      eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hr_ac hr_cc'
    have hb'c' : b' - c' = r • (b - c) := by
      rw [hb'_eq, hc'_eq]; simp only [AffineMap.lineMap_apply_module]; module
    have hdist_b'c' : dist b' c' = r * dist b c := by
      rw [dist_eq_norm, hb'c', norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    calc
      dist a b' * dist b c = (r * dist a b) * dist b c := by rw [hr_ab]
      _ = (r * dist b c) * dist a b := by ring
      _ = dist b' c' * dist a b := by rw [hdist_b'c']

/-- Every nontrivial strictly convex real normed space models `D1`–`D5`. -/
public theorem normed_models_edBaseGeom (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [Nontrivial E] :
    realEdStruct E ⊨ edBaseGeomTheory := by
  intro φ hφ
  rcases mem_edBaseGeomTheory_cases φ hφ with rfl | rfl | rfl | rfl | rfl
  · exact normed_models_d1 E
  · exact normed_models_d2 E
  · exact normed_models_d3 E
  · exact normed_models_d4 E
  · exact normed_models_d5 E

end RcfAndNormedBase

section DimensionAndHigherModels

private lemma d6n_of_equilateral_fin {P : Type} (d : P → P → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → P) (r : ℝ) (hr : r ≠ 0)
    (hdist : ∀ i j : Fin (n + 1), i ≠ j → d (p i) (p j) = r) :
    @MSSentence.Realize GeomSort edLang (realEdStruct P) (realEdMSStructure P d)
      (d6nSentence n) := by
  let := realEdMSStructure P d
  rw [realize_d6nSentence hn]
  refine ⟨p, ?_, ?_⟩
  · simp only [realEd_geomDist, realEd_geomZero]
    have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ :=
      fun h ↦ absurd (Fin.mk.inj h) (by omega)
    rw [hdist _ _ h01]; exact hr
  · intro i j hij
    simp only [realEd_geomDist]
    have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ :=
      fun h ↦ absurd (Fin.mk.inj h) (by omega)
    rw [hdist _ _ h01, hdist i j (ne_of_lt hij)]

private lemma d7n_of_equilateral_bound {P : Type} [PseudoMetricSpace P] (n : ℕ)
    (hbound : ∀ S : Set P, PaperLib.Metric.IsEquilateral S → S.encard ≤ (n : ℕ∞) + 1) :
    realEdStruct P ⊨ d7nSentence n := by
  rw [realize_d7nSentence]
  intro p hpair
  simp only [realEd_geomDist, realEd_geomZero]
  by_contra hne
  let S : Set P := Set.range p
  have hS_eq : PaperLib.Metric.IsEquilateral S := by
    rw [PaperLib.Metric.isEquilateral_iff_exists]
    refine ⟨dist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩), ?_⟩
    rw [PaperLib.Metric.isEquilateralWith_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hpair i j hlt).symm
    · exact False.elim (hij (congrArg p heq))
    · rw [dist_comm]; exact (hpair j i hgt).symm
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hij_ne
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have h01 : dist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) = dist (p i) (p j) := hpair i j hlt
      rw [hij, dist_self] at h01; exact hne h01
    · exact hij_ne heq
    · have h01 : dist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) = dist (p j) (p i) := hpair j i hgt
      rw [hij, dist_self] at h01; exact hne h01
  have hencard : S.encard = ((n + 2 : ℕ) : ℕ∞) := by
    simp only [S]; rw [hp_inj.encard_range]; simp
  have hle := hbound S hS_eq
  rw [hencard] at hle
  have hnat : n + 2 ≤ n + 1 := Nat.cast_le.mp hle
  omega

private lemma piLpSimplex_tuple {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ∃ f : Fin (n + 1) → PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ),
      ∀ i j : Fin (n + 1), i ≠ j → dist (f i) (f j) = (2 : ℝ) ^ (1 / p) := by
  have hfin : (PaperLib.Metric.piLpSimplex p n).Finite :=
    PaperLib.Metric.finite_piLpSimplex p n
  have hcard : hfin.toFinset.card = n + 1 := by
    rw [← Set.ncard_eq_toFinset_card (PaperLib.Metric.piLpSimplex p n) hfin]
    exact PaperLib.Metric.ncard_piLpSimplex hp n
  let e : hfin.toFinset ≃ Fin (n + 1) := hfin.toFinset.equivFinOfCardEq hcard
  refine ⟨fun i ↦ (e.symm i).1, fun i j hij ↦ ?_⟩
  have hiset : (e.symm i).1 ∈ PaperLib.Metric.piLpSimplex p n :=
    hfin.mem_toFinset.mp (e.symm i).2
  have hjset : (e.symm j).1 ∈ PaperLib.Metric.piLpSimplex p n :=
    hfin.mem_toFinset.mp (e.symm j).2
  have hne : (e.symm i).1 ≠ (e.symm j).1 :=
    fun h ↦ hij (e.symm.injective (Subtype.ext h))
  exact (PaperLib.Metric.isEquilateralWith_iff.mp
    (PaperLib.Metric.isEquilateralWith_piLpSimplex hp n)) hiset hjset hne

private lemma models_edTheory_of_models_ednTheory_two {M : GeomSort → Type}
    [edLang.MSStructure M] (h2 : M ⊨ ednTheory 2) :
    M ⊨ edTheory := by
  rw [models_edTheory_iff]
  rw [models_ednTheory_iff] at h2
  rcases h2 with ⟨hrcf, h1, h2', h3, h4, h5, hd6, hd7⟩
  refine ⟨hrcf, h1, h2', h3, h4, h5, ?_, ?_⟩
  · rw [realize_d6Sentence]
    rw [realize_d6nSentence (by omega)] at hd6
    obtain ⟨p, hne, hpair⟩ := hd6
    exact ⟨p 0, p 1, p 2, hne, hpair 0 2 (by decide), hpair 1 2 (by decide)⟩
  · rw [realize_d7Sentence]
    rw [realize_d7nSentence 2] at hd7
    intro p₀ p₁ p₂ p₃ ⟨h02, h03, h12, h13, h23⟩
    refine hd7 ![p₀, p₁, p₂, p₃] fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val] at hij ⊢
    all_goals omega

/-- `n`-dimensional Euclidean space `(ℝ^n, ‖·‖_2)` models `ednTheory n` for all `n ≥ 2`. -/
public theorem edRealEucNStructure_models_ednTheory {n : ℕ} (hn : 2 ≤ n) :
    edRealEucNStructure n ⊨ ednTheory n := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [nontrivial_iff_exists_ne 0]
    exact ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, by omega⟩) h
      simp at h0⟩
  rw [models_ednTheory_iff]
  refine ⟨rcf_models_real _ _, normed_models_d1 _, normed_models_d2 _, normed_models_d3 _,
    normed_models_d4 _, normed_models_d5 _, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := piLpSimplex_tuple (p := 2) (by norm_num) n
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    let f' : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm (WithLp.equiv (ENNReal.ofReal 2) (Fin n → ℝ) (f i))
    refine d6n_of_equilateral_fin dist hn1 f' ((2 : ℝ) ^ (1 / (2 : ℝ)))
      (by positivity) fun i j hij ↦ ?_
    have hdist_eq : dist (f' i) (f' j) = dist (f i) (f j) := by
      rw [EuclideanSpace.dist_eq]
      have hfi : dist (f i) (f j) = √(∑ k, dist (f i k) (f j k) ^ 2) := by
        have hcast : ∀ a b : PiLp (ENNReal.ofReal 2) (fun _ : Fin n ↦ ℝ),
            dist a b = √(∑ k, dist (a k) (b k) ^ 2) := by
          rw [h2]; exact PiLp.dist_eq_of_L2
        exact hcast (f i) (f j)
      rw [hfi]; rfl
    rw [hdist_eq, hf i j hij]
  · refine d7n_of_equilateral_bound n fun S hS ↦ ?_
    simpa using PaperLib.Metric.encard_le_finrank_add_one_of_isEquilateral hS

/-- Standard Euclidean plane `(ℝ^2, ‖·‖_2)` models `edTheory` (Section 5). -/
public theorem edRealEucStructure_models_edTheory :
    edRealEucStructure ⊨ edTheory :=
  models_edTheory_of_models_ednTheory_two (edRealEucNStructure_models_ednTheory (le_refl 2))

/-- `n`-dimensional `l^4` space `(ℝ^n, ‖·‖_4)` models `ednTheory n` for all `n ≥ 2`. -/
public theorem edRealL4NStructure_models_ednTheory {n : ℕ} (hn : 2 ≤ n) :
    edRealL4NStructure n ⊨ ednTheory n := by
  have hn1 : 1 ≤ n := by omega
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have : Fact (1 ≤ ENNReal.ofReal 4) := ⟨le_of_lt hp1⟩
  have : StrictConvexSpace ℝ (PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ)) :=
    PiLp.strictConvexSpace hp1 ENNReal.ofReal_ne_top
  have : Nontrivial (PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ)) := by
    rw [nontrivial_iff_exists_ne 0]
    exact ⟨PiLp.single (ENNReal.ofReal 4) ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun x : PiLp (ENNReal.ofReal 4) (fun _ : Fin n ↦ ℝ) ↦
        x ⟨0, by omega⟩) h
      simp at h0⟩
  rw [models_ednTheory_iff]
  refine ⟨rcf_models_real _ _, normed_models_d1 _, normed_models_d2 _, normed_models_d3 _,
    normed_models_d4 _, normed_models_d5 _, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := piLpSimplex_tuple (p := 4) (by norm_num) n
    exact d6n_of_equilateral_fin dist hn1 f ((2 : ℝ) ^ (1 / (4 : ℝ))) (by positivity) hf
  · exact d7n_of_equilateral_bound n fun S hS ↦
      PaperLib.Metric.encard_le_add_one_of_isEquilateral_piLp (p := 4) (by norm_num)
        (by norm_num) hS

/-- Two-dimensional `l^4` plane `(ℝ^2, ‖·‖_4)` models `edTheory` (Section 7 countermodel). -/
public theorem edRealL4Structure_models_edTheory :
    edRealL4Structure ⊨ edTheory :=
  models_edTheory_of_models_ednTheory_two (edRealL4NStructure_models_ednTheory (le_refl 2))

end DimensionAndHigherModels

section EuclideanPositiveTheorems

/-- `n`-dimensional Euclidean space satisfies Theorem 7 (Pythagoras) for all `n ≥ 2`. -/
public theorem edRealEucNStructure_models_thm7Pythagoras {n : ℕ} (hn : 2 ≤ n) :
    edRealEucNStructure n ⊨ thm7PythagorasSentence := by
  have _ := hn
  rw [realize_thm7PythagorasSentence]
  intro a b c hright
  simp only [realEd_geomAdd, realEd_geomMul, realEd_geomDist]
  rw [geomRightAngle_iff] at hright
  rcases hright with ⟨_, _, _, a', hbet, hba', hca'⟩
  simp only [realEd_geomBetween, realEd_geomDist] at hbet hba' hca'
  have hmid : a = midpoint ℝ b a' :=
    eq_midpoint_of_dist_eq_half
      (by linarith [dist_comm a b, dist_comm b a', dist_comm a a'])
      (by linarith [dist_comm a a', dist_comm a b, dist_comm b a'])
  have ha'eq : a' = (2 : ℝ) • a - b := by
    have hm := congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • p) hmid
    simp only [midpoint_eq_smul_add, invOf_eq_inv] at hm
    have h2 : (2 : ℝ) • ((2 : ℝ)⁻¹ • (b + a')) = b + a' := by rw [smul_smul]; norm_num
    rw [h2] at hm
    exact eq_sub_of_add_eq' hm.symm
  have hperp : ⟪c - a, b - a⟫ = 0 := by
    have heq := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
      (p₁ := b) (p₂ := a') (c₁ := a) (c₂ := c)
      (by rw [dist_comm b a, dist_comm a' a]; exact hba')
      (by rw [dist_comm b c, dist_comm a' c]; exact hca')
    rw [ha'eq] at heq
    simp only [vsub_eq_sub] at heq
    have hsub : (2 : ℝ) • a - b - b = (2 : ℝ) • (a - b) := by module
    rw [hsub, inner_smul_right] at heq
    have h0 : ⟪c - a, a - b⟫ = 0 := by linarith
    have hneg : ⟪c - a, b - a⟫ = -⟪c - a, a - b⟫ := by rw [← inner_neg_right, neg_sub]
    linarith
  have hsq : dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2 := by
    have hbc_sub : b - c = (b - a) - (c - a) := by module
    rw [dist_eq_norm, hbc_sub, norm_sub_sq_real, real_inner_comm, hperp,
      ← dist_eq_norm, ← dist_eq_norm, dist_comm b a, dist_comm c a]
    ring
  nlinarith

/-- Standard Euclidean plane satisfies Theorem 7 (Pythagoras). -/
public theorem edRealEucStructure_models_thm7Pythagoras :
    edRealEucStructure ⊨ thm7PythagorasSentence :=
  edRealEucNStructure_models_thm7Pythagoras (n := 2) (le_refl 2)

/-- `n`-dimensional Euclidean space satisfies Theorem 9 (Five segments) for all `n ≥ 2`. -/
public theorem edRealEucNStructure_models_thm9FiveSegments {n : ℕ} (hn : 2 ≤ n) :
    edRealEucNStructure n ⊨ thm9FiveSegmentsSentence := by
  have _ := hn
  rw [realize_thm9FiveSegmentsSentence]
  intro a b c d a' b' c' d' ⟨hab, hbet, hbet', hac, hdist_ab, hbc, hbd⟩
  simp only [realEd_geomBetween, realEd_geomDist] at *
  have hw : Wbtw ℝ a b d := dist_add_dist_eq_iff.mp hbet.symm
  have hw' : Wbtw ℝ a' b' d' := dist_add_dist_eq_iff.mp hbet'.symm
  have hdab : 0 < dist a b := dist_pos.mpr hab
  have hab' : a' ≠ b' := by
    intro h; rw [h, dist_self] at hdist_ab; linarith
  obtain ⟨t, ht, rfl⟩ := hw.right_mem_image_Ici_of_left_ne hab
  obtain ⟨t', ht', rfl⟩ := hw'.right_mem_image_Ici_of_left_ne hab'
  have ht1 : 0 ≤ t - 1 := sub_nonneg.mpr ht
  have ht'1 : 0 ≤ t' - 1 := sub_nonneg.mpr ht'
  have hbd_val : dist b (AffineMap.lineMap a b t) = (t - 1) * dist a b := by
    have h1 : ‖1 - t‖ = t - 1 := by rw [← norm_neg, neg_sub, Real.norm_of_nonneg ht1]
    simp [h1]
  have hbd'_val : dist b' (AffineMap.lineMap a' b' t') = (t' - 1) * dist a' b' := by
    have h1 : ‖1 - t'‖ = t' - 1 := by rw [← norm_neg, neg_sub, Real.norm_of_nonneg ht'1]
    simp [h1]
  have htt' : t = t' := by
    have hmul : (t - 1) * dist a b = (t' - 1) * dist a b := by
      rw [← hbd_val, hbd, hbd'_val, hdist_ab]
    linarith [mul_right_cancel₀ hdab.ne' hmul]
  subst htt'
  have hinner : ⟪a - c, b - c⟫ = ⟪a' - c', b' - c'⟫ := by
    have h1 : ‖(a - c) - (b - c)‖ ^ 2 =
        ‖a - c‖ ^ 2 - 2 * ⟪a - c, b - c⟫ + ‖b - c‖ ^ 2 := norm_sub_sq_real _ _
    have h2 : ‖(a' - c') - (b' - c')‖ ^ 2 =
        ‖a' - c'‖ ^ 2 - 2 * ⟪a' - c', b' - c'⟫ + ‖b' - c'‖ ^ 2 := norm_sub_sq_real _ _
    have hab_sub : (a - c) - (b - c) = a - b := by module
    have hab'_sub : (a' - c') - (b' - c') = a' - b' := by module
    rw [hab_sub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hac, hbc, hdist_ab] at h1
    rw [hab'_sub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at h2
    linarith
  have hdiff : AffineMap.lineMap a b t - c = (1 - t) • (a - c) + t • (b - c) := by
    simp only [AffineMap.lineMap_apply_module]; module
  have hdiff' : AffineMap.lineMap a' b' t - c' = (1 - t) • (a' - c') + t • (b' - c') := by
    simp only [AffineMap.lineMap_apply_module]; module
  have hsq : dist c (AffineMap.lineMap a b t) ^ 2 = dist c' (AffineMap.lineMap a' b' t) ^ 2 := by
    rw [dist_comm c _, dist_comm c' _, dist_eq_norm, dist_eq_norm, hdiff, hdiff',
      norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← dist_eq_norm, hac, hbc, hinner]
  nlinarith [dist_nonneg (x := c) (y := AffineMap.lineMap a b t),
    dist_nonneg (x := c') (y := AffineMap.lineMap a' b' t)]

/-- Standard Euclidean plane satisfies Theorem 9 (Five segments). -/
public theorem edRealEucStructure_models_thm9FiveSegments :
    edRealEucStructure ⊨ thm9FiveSegmentsSentence :=
  edRealEucNStructure_models_thm9FiveSegments (n := 2) (le_refl 2)

private lemma wbtw_real_total (α β γ : ℝ) :
    Wbtw ℝ α β γ ∨ Wbtw ℝ β γ α ∨ Wbtw ℝ γ α β := by
  rcases le_total α β with hab | hba
  · rcases le_total β γ with hbc | hcb
    · exact Or.inl (Wbtw.of_le_of_le hab hbc)
    · rcases le_total α γ with hac | hca
      · exact Or.inr (Or.inl (wbtw_comm.mp (Wbtw.of_le_of_le hac hcb)))
      · exact Or.inr (Or.inr (Wbtw.of_le_of_le hca hab))
  · rcases le_total α γ with hac | hca
    · exact Or.inr (Or.inr (wbtw_comm.mp (Wbtw.of_le_of_le hba hac)))
    · rcases le_total β γ with hbc | hcb
      · exact Or.inr (Or.inl (Wbtw.of_le_of_le hbc hca))
      · exact Or.inl (wbtw_comm.mp (Wbtw.of_le_of_le hcb hba))

private lemma tarski_t7_pasch (a b c p q : EuclideanSpace ℝ (Fin 2))
    (hbcp : Wbtw ℝ b c p) (haqb : Wbtw ℝ a q b) :
    ∃ t : EuclideanSpace ℝ (Fin 2), Wbtw ℝ p t q ∧ Wbtw ℝ a t c := by
  rw [← mem_segment_iff_wbtw, segment_eq_image₂] at hbcp haqb
  rcases hbcp with ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁, hab₁⟩, hcs⟩
  rcases haqb with ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂, hab₂⟩, hqs⟩
  dsimp only at hcs hqs
  let D : ℝ := a₁ * a₂ + b₂
  have hD_eq : D = b₁ * b₂ + a₁ := by
    calc
      a₁ * a₂ + b₂ = a₁ * (1 - b₂) + b₂ := by rw [← hab₂]; ring
      _ = (1 - a₁) * b₂ + a₁ := by ring
      _ = b₁ * b₂ + a₁ := by rw [← hab₁]; ring
  have hD_nonneg : 0 ≤ D := by positivity
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have hb₂0 : b₂ = 0 := by nlinarith [mul_nonneg ha₁ ha₂]
    have ha₂1 : a₂ = 1 := by linarith
    have hqa : q = a := by rw [← hqs, ha₂1, hb₂0]; simp
    refine ⟨a, ?_, wbtw_self_left ℝ a c⟩
    rw [hqa]; exact wbtw_self_right ℝ p a
  · have hD'pos : 0 < b₁ * b₂ + a₁ := hD_eq ▸ hDpos
    let t : EuclideanSpace ℝ (Fin 2) :=
      ((a₁ * a₂) / (a₁ * a₂ + b₂)) • a + (b₂ / (a₁ * a₂ + b₂)) • c
    refine ⟨t, ?_, ?_⟩
    · rw [← mem_segment_iff_wbtw, mem_segment_iff_div]
      refine ⟨b₁ * b₂, a₁, by positivity, ha₁, hD'pos, ?_⟩
      have hvec : (b₁ * b₂) • p + a₁ • q = (a₁ * a₂) • a + b₂ • c := by
        rw [← hcs, ← hqs]; module
      have hdiv :
          ((b₁ * b₂) / (b₁ * b₂ + a₁)) • p + (a₁ / (b₁ * b₂ + a₁)) • q =
            (b₁ * b₂ + a₁)⁻¹ • ((b₁ * b₂) • p + a₁ • q) := by
        rw [smul_add, smul_smul, smul_smul]; ring_nf
      rw [hdiv, hvec, ← hD_eq]
      simp only [t, D, smul_add, smul_smul]; ring_nf
    · rw [← mem_segment_iff_wbtw, mem_segment_iff_div]
      exact ⟨a₁ * a₂, b₂, by positivity, hb₂, hDpos, rfl⟩

private lemma tarski_t8_lower_dim :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      ¬ Wbtw ℝ a b c ∧ ¬ Wbtw ℝ b c a ∧ ¬ Wbtw ℝ c a b := by
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hab : dist a b = 1 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [a, b]
  have hac : dist a c = 1 := by rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [a, c]
  have hbc : dist b c = √2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [b, c]; norm_num
  have hsqrt1 : 1 < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2 : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · rw [← dist_add_dist_eq_iff, hab, hbc, hac]; linarith
  · rw [← dist_add_dist_eq_iff, dist_comm b a, dist_comm c a, hbc, hac, hab]; linarith
  · rw [← dist_add_dist_eq_iff, dist_comm c a, dist_comm c b, hac, hab, hbc]; linarith

private lemma tarski_t9_upper_dim (p q t u v : EuclideanSpace ℝ (Fin 2))
    (hpq : p ≠ q) (ht : dist t p = dist t q) (hu : dist u p = dist u q)
    (hv : dist v p = dist v q) :
    Wbtw ℝ t u v ∨ Wbtw ℝ u v t ∨ Wbtw ℝ v t u := by
  let m : EuclideanSpace ℝ (Fin 2) := midpoint ℝ p q
  let d₀ : ℝ := q 0 - p 0
  let d₁ : ℝ := q 1 - p 1
  let dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-d₁, d₀]
  have hd_ne : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h.1 |>.symm
    · exact sub_eq_zero.mp h.2 |>.symm
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2), dist x p = dist x q →
      ∃ s : ℝ, x = s • dir + m := by
    intro x hx
    have hmem : x ∈ AffineSubspace.perpBisector p q :=
      AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hx
    have hinner : ⟪x -ᵥ m, q -ᵥ p⟫ = 0 :=
      AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp hmem
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner
    simp only [vsub_eq_sub, PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at hinner
    rcases hd_ne with hd₀ | hd₁
    · refine ⟨(x 1 - m 1) / d₀, ?_⟩
      ext i
      fin_cases i
      · change x.ofLp 0 = ((x.ofLp 1 - m.ofLp 1) / d₀) * (-d₁) + m.ofLp 0
        have heq : (x.ofLp 0 - m.ofLp 0) * d₀ = -((x.ofLp 1 - m.ofLp 1) * d₁) := by
          dsimp only [d₀, d₁]; linarith
        field_simp [hd₀]; linarith
      · change x.ofLp 1 = ((x.ofLp 1 - m.ofLp 1) / d₀) * d₀ + m.ofLp 1
        field_simp [hd₀]; ring
    · refine ⟨-(x 0 - m 0) / d₁, ?_⟩
      ext i
      fin_cases i
      · change x.ofLp 0 = (-(x.ofLp 0 - m.ofLp 0) / d₁) * (-d₁) + m.ofLp 0
        field_simp [hd₁]; ring
      · change x.ofLp 1 = (-(x.ofLp 0 - m.ofLp 0) / d₁) * d₀ + m.ofLp 1
        have heq : (x.ofLp 1 - m.ofLp 1) * d₁ = -((x.ofLp 0 - m.ofLp 0) * d₀) := by
          dsimp only [d₀, d₁]; linarith
        field_simp [hd₁]; linarith
  obtain ⟨α, rfl⟩ := hcoord t ht
  obtain ⟨β, rfl⟩ := hcoord u hu
  obtain ⟨γ, rfl⟩ := hcoord v hv
  let f : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap m (dir + m)
  have hf_apply : ∀ s : ℝ, f s = s • dir + m := by
    intro s; simp only [f, AffineMap.lineMap_apply_module]; module
  rcases wbtw_real_total α β γ with h | h | h
  · exact Or.inl (by simpa only [hf_apply] using h.map f)
  · exact Or.inr (Or.inl (by simpa only [hf_apply] using h.map f))
  · exact Or.inr (Or.inr (by simpa only [hf_apply] using h.map f))

private lemma tarski_t10_euclid (a b c u v : EuclideanSpace ℝ (Fin 2))
    (hau : a ≠ u) (hbuc : Wbtw ℝ b u c) (hauv : Wbtw ℝ a u v) :
    ∃ p q : EuclideanSpace ℝ (Fin 2), Wbtw ℝ p v q ∧ Wbtw ℝ a b p ∧ Wbtw ℝ a c q := by
  obtain ⟨t, ht, rfl⟩ := hauv.right_mem_image_Ici_of_left_ne hau
  refine ⟨AffineMap.lineMap a b t, AffineMap.lineMap a c t, ?_, ?_, ?_⟩
  · have hmap := hbuc.map (AffineMap.homothety a t)
    simpa only [AffineMap.homothety_apply, AffineMap.lineMap_apply] using hmap
  · have h := wbtw_smul_vadd_smul_vadd_of_nonneg_of_le a (b - a)
      (by norm_num : (0 : ℝ) ≤ 1) ht
    simpa only [one_smul, vsub_eq_sub, sub_add_cancel, AffineMap.lineMap_apply,
      vadd_eq_add] using h
  · have h := wbtw_smul_vadd_smul_vadd_of_nonneg_of_le a (c - a)
      (by norm_num : (0 : ℝ) ≤ 1) ht
    simpa only [one_smul, vsub_eq_sub, sub_add_cancel, AffineMap.lineMap_apply,
      vadd_eq_add] using h

private lemma tarski_t11_continuity (A B : Set (EuclideanSpace ℝ (Fin 2)))
    (hcut : ∃ a : EuclideanSpace ℝ (Fin 2), ∀ p ∈ A, ∀ q ∈ B, Wbtw ℝ a p q) :
    ∃ b : EuclideanSpace ℝ (Fin 2), ∀ p ∈ A, ∀ q ∈ B, Wbtw ℝ p b q := by
  obtain ⟨a, ha⟩ := hcut
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · by_cases hne : ∃ p₀ ∈ A, p₀ ≠ a
      · obtain ⟨p₀, hp₀A, hp₀_ne⟩ := hne
        let v : EuclideanSpace ℝ (Fin 2) := p₀ - a
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hp₀_ne
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have hq_ray : ∀ q ∈ B, q = (dist a q / ‖v‖) • v + a := by
          intro q hqB
          obtain ⟨t, ht, hqt⟩ := (ha p₀ hp₀A q hqB).right_mem_image_Ici_of_left_ne hp₀_ne.symm
          have hq_eq : q = t • v + a := by rw [← hqt, AffineMap.lineMap_apply]; rfl
          have ht0 : 0 ≤ t := le_trans (by norm_num) ht
          have hdist : dist a q = t * ‖v‖ := by
            rw [dist_comm, hq_eq, dist_eq_norm, add_sub_cancel_right, norm_smul,
              Real.norm_of_nonneg ht0]
          rw [hdist, mul_div_cancel_right₀ _ hv_pos.ne']; exact hq_eq
        obtain ⟨q₀, hq₀B⟩ := hB
        have hp_ray : ∀ p ∈ A, p = (dist a p / ‖v‖) • v + a := by
          intro p hpA
          have hp_seg : p ∈ segment ℝ a q₀ := mem_segment_iff_wbtw.mpr (ha p hpA q₀ hq₀B)
          rw [segment_eq_image_lineMap] at hp_seg
          obtain ⟨s, ⟨hs0, _⟩, hps⟩ := hp_seg
          have hq₀_eq : q₀ = (dist a q₀ / ‖v‖) • v + a := hq_ray q₀ hq₀B
          let c : ℝ := s * (dist a q₀ / ‖v‖)
          have hc0 : 0 ≤ c := by positivity
          have hp_eq : p = c • v + a := by
            rw [← hps, AffineMap.lineMap_apply, hq₀_eq]
            simp only [vsub_eq_sub, add_sub_cancel_right, vadd_eq_add, c, smul_smul]
          have hdist : dist a p = c * ‖v‖ := by
            rw [dist_comm, hp_eq, dist_eq_norm, add_sub_cancel_right, norm_smul,
              Real.norm_of_nonneg hc0]
          rw [hdist, mul_div_cancel_right₀ _ hv_pos.ne']; exact hp_eq
        have hd_le : ∀ p ∈ A, ∀ q ∈ B, dist a p ≤ dist a q := by
          intro p hpA q hqB
          have htri := dist_add_dist_eq_iff.mpr (ha p hpA q hqB)
          linarith [dist_nonneg (x := p) (y := q)]
        let S : Set ℝ := (fun p ↦ dist a p) '' A
        have hS_ne : S.Nonempty := hA.image _
        have hS_bdd : BddAbove S :=
          ⟨dist a q₀, by rintro _ ⟨p, hpA, rfl⟩; exact hd_le p hpA q₀ hq₀B⟩
        let r : ℝ := sSup S
        refine ⟨(r / ‖v‖) • v + a, fun p hpA q hqB ↦ ?_⟩
        have hpr : dist a p ≤ r := le_csSup hS_bdd ⟨p, hpA, rfl⟩
        have hrq : r ≤ dist a q :=
          csSup_le hS_ne (by rintro _ ⟨p', hp'A, rfl⟩; exact hd_le p' hp'A q hqB)
        have hw_real : Wbtw ℝ (dist a p / ‖v‖) (r / ‖v‖) (dist a q / ‖v‖) :=
          Wbtw.of_le_of_le (div_le_div_of_nonneg_right hpr hv_pos.le)
            (div_le_div_of_nonneg_right hrq hv_pos.le)
        let f : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap a (v + a)
        have hf_apply : ∀ s : ℝ, f s = s • v + a := by
          intro s; simp only [f, AffineMap.lineMap_apply_module]; module
        have hmap := hw_real.map f
        rw [hf_apply, hf_apply, hf_apply, ← hp_ray p hpA, ← hq_ray q hqB] at hmap
        exact hmap
      · push Not at hne
        refine ⟨a, fun p hpA q _ ↦ ?_⟩
        rw [hne p hpA]; exact wbtw_self_left ℝ a q
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      refine ⟨0, fun _ _ _ hqB ↦ False.elim ?_⟩
      rw [hB] at hqB; exact hqB
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    refine ⟨0, fun _ hpA _ _ ↦ False.elim ?_⟩
    rw [hA] at hpA; exact hpA

/-- The induced `tarskiLang`-structure on `(ℝ^2, ‖·‖_2)` models Tarski's `tarskiTheory`
(`T1`–`T11`). -/
public theorem tarskiStructureOfEd_edRealEucStructure_models_tarskiTheory :
    @_root_.FirstOrder.Language.Theory.Model _ (edRealEucStructure .point)
      (tarskiStructureOfEd edRealEucStructure) tarskiTheory := by
  let := tarskiStructureOfEd edRealEucStructure
  have hbtw : ∀ a b c : EuclideanSpace ℝ (Fin 2), tarskiBetween a b c ↔ Wbtw ℝ a b c := by
    intro a b c
    change geomBetween (M := edRealEucStructure) a b c ↔ Wbtw ℝ a b c
    rw [realEd_geomBetween, eq_comm, dist_add_dist_eq_iff]
  have hcong : ∀ a b c d : EuclideanSpace ℝ (Fin 2),
      tarskiCong a b c d ↔ dist a b = dist c d := by
    intro a b c d
    change geomDist (M := edRealEucStructure) a b =
      geomDist (M := edRealEucStructure) c d ↔ dist a b = dist c d
    rw [realEd_geomDist, realEd_geomDist]
  rw [FirstOrder.Language.Theory.model_iff]
  intro φ hφ
  have hmem : φ ∈ ({ t1Sentence, t2Sentence, t3Sentence, t4Sentence, t5Sentence,
      t6Sentence, t7Sentence, t8Sentence, t9Sentence, t10Sentence } :
      Set tarskiLang.Sentence) ∪
      { ψ | ∃ (k : ℕ) (Φ Ψ : tarskiLang.BoundedFormula Empty (k + 1)),
        ψ = t11Sentence k Φ Ψ } := hφ
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem
  rcases hmem with h | ⟨k, Φ, Ψ, rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [realize_t1Sentence]; intro p q; rw [hcong]; exact dist_comm p q
    · rw [realize_t2Sentence]; intro p q s t u v ⟨h1, h2⟩; rw [hcong] at *; exact h1.symm.trans h2
    · rw [realize_t3Sentence]; intro p q t h; rw [hcong] at h; simpa using h
    · rw [realize_t4Sentence]
      intro p q u v
      have hd4 := normed_models_d4 (EuclideanSpace ℝ (Fin 2))
      rw [realize_d4Sentence] at hd4
      have hnonneg : @geomLe (realEdStruct (EuclideanSpace ℝ (Fin 2)))
          (realEdMSStructure _ dist) 0 (dist u v) :=
        (realEd_geomLe _ dist 0 (dist u v)).mpr dist_nonneg
      obtain ⟨a, hbet, hd⟩ := hd4 p q (dist u v) hnonneg
      exact ⟨a, (hbtw p q a).mpr (dist_add_dist_eq_iff.mp
        ((realEd_geomBetween _ dist p q a).mp hbet).symm), (hcong q a u v).mpr hd⟩
    · rw [realize_t5Sentence]
      intro a b c d a' b' c' d' ⟨hab, h1, h2, h3, h4, h5, h6⟩
      have hd5 := realize_thm9FiveSegmentsSentence.mp edRealEucStructure_models_thm9FiveSegments
      rw [hbtw] at h1 h2; rw [hcong] at *
      exact hd5 a b c d a' b' c' d' ⟨hab,
        (realEd_geomBetween _ dist a b d).mpr (dist_add_dist_eq_iff.mpr h1).symm,
        (realEd_geomBetween _ dist a' b' d').mpr (dist_add_dist_eq_iff.mpr h2).symm,
        h3, h4, h5, h6⟩
    · rw [realize_t6Sentence]; intro p t h; rw [hbtw] at h
      exact ((wbtw_self_iff (R := ℝ)).mp h).symm
    · rw [realize_t7Sentence]
      intro a b c p q ⟨h1, h2⟩; rw [hbtw] at h1 h2
      obtain ⟨t, ht1, ht2⟩ := tarski_t7_pasch a b c p q h1 h2
      exact ⟨t, (hbtw p t q).mpr ht1, (hbtw a t c).mpr ht2⟩
    · rw [realize_t8Sentence]
      obtain ⟨a, b, c, h1, h2, h3⟩ := tarski_t8_lower_dim
      exact ⟨a, b, c, fun h ↦ h1 ((hbtw a b c).mp h), fun h ↦ h2 ((hbtw b c a).mp h),
        fun h ↦ h3 ((hbtw c a b).mp h)⟩
    · rw [realize_t9Sentence]
      intro p q t u v ⟨hpq, h1, h2, h3⟩; rw [hcong] at h1 h2 h3
      rcases tarski_t9_upper_dim p q t u v hpq h1 h2 h3 with h | h | h
      · exact Or.inl ((hbtw t u v).mpr h)
      · exact Or.inr (Or.inl ((hbtw u v t).mpr h))
      · exact Or.inr (Or.inr ((hbtw v t u).mpr h))
    · rw [realize_t10Sentence]
      intro a b c u v ⟨hau, h1, h2⟩; rw [hbtw] at h1 h2
      obtain ⟨p, q, hp1, hp2, hp3⟩ := tarski_t10_euclid a b c u v hau h1 h2
      exact ⟨p, q, (hbtw p v q).mpr hp1, (hbtw a b p).mpr hp2, (hbtw a c q).mpr hp3⟩
  · rw [realize_t11Sentence]
    intro xs ⟨a, ha⟩
    have hcut : ∃ a' : EuclideanSpace ℝ (Fin 2),
        ∀ p ∈ { p | Φ.Realize Empty.elim (Fin.snoc xs p) },
        ∀ q ∈ { q | Ψ.Realize Empty.elim (Fin.snoc xs q) }, Wbtw ℝ a' p q :=
      ⟨a, fun p hp q hq ↦ (hbtw a p q).mp (ha p q hp hq)⟩
    obtain ⟨b, hb⟩ := tarski_t11_continuity _ _ hcut
    exact ⟨b, fun p q hp hq ↦ (hbtw p b q).mpr (hb p hp q hq)⟩

end EuclideanPositiveTheorems

section TriangleInequalityAndSimModels

/-- Every pseudometric space satisfies Theorem 8 (the triangle inequality) in `realEdStruct P`. -/
public theorem realEd_models_thm8TriangleInequality (P : Type) [PseudoMetricSpace P] :
    @FirstOrder.MSLanguage.MSSentence.Realize _ edLang (realEdStruct P)
      (realEdMSStructure P dist) thm8TriangleInequalitySentence := by
  let := realEdMSStructure P dist
  rw [realize_thm8TriangleInequalitySentence]
  intro a b c
  simp only [realEd_geomLe, realEd_geomAdd, realEd_geomDist]
  exact dist_triangle_right a b c

/-- Standard Euclidean plane `(ℝ², ‖·‖₂)` satisfies Theorem 4 (`SSS → AAA` similarity). -/
public theorem edRealEucStructure_models_thm4SimSssAaa :
    edRealEucStructure ⊨ thm4SimSssAaaSentence :=
  edTheory_models_thm4SimSssAaa_of_triangleIneq edRealEucStructure_models_edTheory
    (realEd_models_thm8TriangleInequality _)

/-- Two-dimensional `l⁴` plane `(ℝ², ‖·‖₄)` satisfies Theorem 4 (`SSS → AAA` similarity). -/
public theorem edRealL4Structure_models_thm4SimSssAaa :
    edRealL4Structure ⊨ thm4SimSssAaaSentence := by
  have : Fact (1 ≤ ENNReal.ofReal 4) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
  exact edTheory_models_thm4SimSssAaa_of_triangleIneq edRealL4Structure_models_edTheory
    (realEd_models_thm8TriangleInequality (PiLp (ENNReal.ofReal 4) (fun _ : Fin 2 ↦ ℝ)))

end TriangleInequalityAndSimModels

end Papers.arxiv_2511_08494
