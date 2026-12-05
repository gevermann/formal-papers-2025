module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yelda Gülfırat, Mehmet Ünver, "New
   generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators",
   arXiv:2510.15605 (v1), https://arxiv.org/abs/2510.15605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.TriangularNorm
public import PaperLib.Order.Lattice.TriangularNormDuality
public import PaperLib.Probability.ProbabilisticMetric.TConormDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Finset.Fold
public import Mathlib.Topology.UnitInterval
import PaperLib.Probability.ProbabilisticMetric.LingMostertShields
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Archimedean t-Norms, Additive Generators, and Note 1

This module formalizes Section 2's theory of continuous Archimedean t-norms and t-conorms,
their additive generators and pseudo-inverses, Theorem 1 (repaired), Remark 1, and Note 1
from Gülfırat and Ünver (arXiv:2510.15605v1), together with the unified `ArchimedeanGenerator`
interface and its algebraic-product instance used in Section 3:
- Archimedean predicates (`IsArchimedeanTNorm`, `IsArchimedeanSNorm`) and additive generator
  predicates (`IsTNormGenerator`, `IsTConormGenerator`),
- Pseudo-inverses `tnormPseudoInv` and `tconormPseudoInv` on `[0, 1]` with full order,
  continuity, and composition API,
- Theorem 1 (`theorem1_continuous_archimedean_iff_exists_generator`, Klement–Mesiar–Pap 2004,
  with the repaired strict diagonal inequality `T x x < x` for `x ∈ (0, 1)` and `g 1 = 0`),
- Remark 1 (`remark1_dual_tconorm_generator`),
- Note 1 counterexamples (`godel_continuous_and_diag_le`,
  `godel_not_exists_additiveGenerator`, `lukasiewicz_generator_zero_lt_top`),
- The unified `ArchimedeanGenerator` structure (`id`, `op`, `scale`, `fold_op_scale`) and its
  strict algebraic t-norm specialization `algebraicTNormGen`.

All theorems are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2510_15605

open unitInterval ENNReal

/-! ### Archimedean and Additive Generator Predicates -/

/-- A t-norm `T` on `[0, 1]` is Archimedean (in the continuous setting, Klement–Mesiar–Pap)
if `T x x < x` for every `x ∈ (0, 1)`. -/
def IsArchimedeanTNorm (T : I → I → I) : Prop :=
  ∀ x : I, 0 < x → x < 1 → T x x < x

theorem isArchimedeanTNorm_iff {T : I → I → I} :
    IsArchimedeanTNorm T ↔ ∀ x : I, 0 < x → x < 1 → T x x < x := by rfl

/-- A t-conorm `S` on `[0, 1]` is Archimedean if `x < S x x` for every `x ∈ (0, 1)`. -/
def IsArchimedeanSNorm (S : I → I → I) : Prop :=
  ∀ x : I, 0 < x → x < 1 → x < S x x

theorem isArchimedeanSNorm_iff {S : I → I → I} :
    IsArchimedeanSNorm S ↔ ∀ x : I, 0 < x → x < 1 → x < S x x := by rfl

/-- A continuous additive generator of a t-norm is a continuous, strictly decreasing map
`g : [0, 1] → [0, ∞]` satisfying `g 1 = 0`. -/
def IsTNormGenerator (g : I → ℝ≥0∞) : Prop :=
  Continuous g ∧ StrictAnti g ∧ g 1 = 0

theorem isTNormGenerator_iff {g : I → ℝ≥0∞} :
    IsTNormGenerator g ↔ Continuous g ∧ StrictAnti g ∧ g 1 = 0 := by rfl

/-- A continuous additive generator of a t-conorm is a continuous, strictly increasing map
`h : [0, 1] → [0, ∞]` satisfying `h 0 = 0`. -/
def IsTConormGenerator (h : I → ℝ≥0∞) : Prop :=
  Continuous h ∧ StrictMono h ∧ h 0 = 0

theorem isTConormGenerator_iff {h : I → ℝ≥0∞} :
    IsTConormGenerator h ↔ Continuous h ∧ StrictMono h ∧ h 0 = 0 := by rfl

private lemma strictAnti_symm : StrictAnti (σ : I → I) := fun _ _ hxy ↦
  sub_lt_sub_left (Subtype.coe_lt_coe.mpr hxy) 1

private lemma symm_le_symm_iff (x y : I) : σ x ≤ σ y ↔ y ≤ x := by
  change (1 : ℝ) - (x : ℝ) ≤ 1 - (y : ℝ) ↔ (y : ℝ) ≤ (x : ℝ)
  constructor <;> intro h <;> linarith

/-- Reflecting a t-norm additive generator `g` via `x ↦ 1 - x` yields a t-conorm additive
generator. -/
theorem IsTNormGenerator.dual {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) :
    IsTConormGenerator (fun x ↦ g (σ x)) :=
  ⟨hg.1.comp continuous_symm, fun _ _ hxy ↦ hg.2.1 (strictAnti_symm hxy),
    by simpa only [symm_zero] using hg.2.2⟩

/-- Reflecting a t-conorm additive generator `h` via `x ↦ 1 - x` yields a t-norm additive
generator. -/
theorem IsTConormGenerator.dual {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) :
    IsTNormGenerator (fun x ↦ h (σ x)) :=
  ⟨hh.1.comp continuous_symm, fun _ _ hxy ↦ hh.2.1 (strictAnti_symm hxy),
    by simpa only [symm_one] using hh.2.2⟩

/-- No function `I → ℝ≥0∞` can simultaneously be a t-norm generator and a t-conorm generator. -/
theorem IsTNormGenerator.not_isTConormGenerator {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) :
    ¬ IsTConormGenerator g := fun hh ↦
  (hg.2.1 (zero_lt_one : (0 : I) < 1)).not_gt (hh.2.1 zero_lt_one)

/-- Composing a t-norm additive generator with an order automorphism of `[0, 1]` yields a t-norm
additive generator. -/
theorem IsTNormGenerator.comp_orderIso {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) (e : I ≃o I) :
    IsTNormGenerator (g ∘ e) := by
  refine ⟨hg.1.comp e.toHomeomorph.continuous, hg.2.1.comp_strictMono e.strictMono, ?_⟩
  change g (e ⊤) = 0
  rw [e.map_top]
  exact hg.2.2

/-! ### Pseudo-Inverses on `[0, 1]` -/

/-- Pseudo-inverse `g^{(-1)}(y) = inf {x ∈ [0, 1] | g x ≤ y}` of a t-norm additive generator. -/
noncomputable def tnormPseudoInv (g : I → ℝ≥0∞) (y : ℝ≥0∞) : I :=
  sInf {x : I | g x ≤ y}

/-- Pseudo-inverse `h^{(-1)}(y) = sup {x ∈ [0, 1] | h x ≤ y}` of a t-conorm additive generator. -/
noncomputable def tconormPseudoInv (h : I → ℝ≥0∞) (y : ℝ≥0∞) : I :=
  sSup {x : I | h x ≤ y}

private lemma apply_tnormPseudoInv_le {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) (y : ℝ≥0∞) :
    g (tnormPseudoInv g y) ≤ y :=
  (isClosed_Iic.preimage hg.1).csInf_mem ⟨1, by simp [hg.2.2]⟩ (OrderBot.bddBelow _)

/-- Galois-type characterization: `g^{(-1)}(y) ≤ x ↔ g x ≤ y`. -/
theorem tnormPseudoInv_le_iff {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) {y : ℝ≥0∞} {x : I} :
    tnormPseudoInv g y ≤ x ↔ g x ≤ y :=
  ⟨fun hx ↦ (hg.2.1.antitone hx).trans (apply_tnormPseudoInv_le hg y),
   fun hgx ↦ csInf_le (OrderBot.bddBelow _) hgx⟩

@[simp]
theorem tnormPseudoInv_zero {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) :
    tnormPseudoInv g 0 = 1 := by
  apply le_antisymm (le_top : tnormPseudoInv g 0 ≤ 1)
  refine le_csInf ⟨1, by simp [hg.2.2]⟩ fun x hx ↦ ?_
  have hgx : g x = g 1 := by rw [hg.2.2]; exact nonpos_iff_eq_zero.mp hx
  exact (hg.2.1.injective hgx).ge

theorem tnormPseudoInv_eq_zero_of_ge {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) {y : ℝ≥0∞}
    (hy : g 0 ≤ y) : tnormPseudoInv g y = 0 :=
  le_antisymm ((tnormPseudoInv_le_iff hg).mpr hy) bot_le

@[simp]
theorem tnormPseudoInv_apply_self {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) (x : I) :
    tnormPseudoInv g (g x) = x :=
  le_antisymm ((tnormPseudoInv_le_iff hg).mpr le_rfl)
    (le_csInf ⟨x, (le_rfl : g x ≤ g x)⟩ fun _ hz ↦ hg.2.1.le_iff_ge.mp hz)

theorem apply_tnormPseudoInv {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) (y : ℝ≥0∞) :
    g (tnormPseudoInv g y) = min y (g 0) := by
  rcases le_total (g 0) y with hy | hy
  · rw [tnormPseudoInv_eq_zero_of_ge hg hy, min_eq_right hy]
  · have hmem : y ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hg.2.2]; exact bot_le, hy⟩
    have hsub : Set.Icc (g 1) (g 0) ⊆ g '' Set.univ :=
      (isPreconnected_univ.image g hg.1.continuousOn).Icc_subset
        ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩
    rcases hsub hmem with ⟨x, _, hx⟩
    rw [← hx, tnormPseudoInv_apply_self hg, hx, min_eq_left hy]

theorem antitone_tnormPseudoInv {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) :
    Antitone (tnormPseudoInv g) := fun y₁ _ hle ↦
  (tnormPseudoInv_le_iff hg).mpr ((apply_tnormPseudoInv_le hg y₁).trans hle)

theorem continuous_tnormPseudoInv {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) :
    Continuous (tnormPseudoInv g) := by
  rw [OrderTopology.topology_eq_generate_intervals (α := I), continuous_generateFrom_iff]
  rintro _ ⟨a, rfl | rfl⟩
  · have hpre : tnormPseudoInv g ⁻¹' Set.Ioi a = Set.Iio (g a) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, ← not_le, tnormPseudoInv_le_iff hg]
    rw [hpre]; exact isOpen_Iio
  · by_cases ha : a = 0
    · subst ha
      have hpre : tnormPseudoInv g ⁻¹' Set.Iio (0 : I) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact bot_le
      rw [hpre]; exact isOpen_empty
    · have ha0 : (0 : I) < a := bot_lt_iff_ne_bot.mpr ha
      have hpre : tnormPseudoInv g ⁻¹' Set.Iio a = Set.Ioi (g a) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
        refine ⟨fun hlt ↦ (hg.2.1 hlt).trans_le (apply_tnormPseudoInv_le hg y), fun hgt ↦ ?_⟩
        have hlt_min : g a < min y (g 0) := lt_min hgt (hg.2.1 ha0)
        rw [← apply_tnormPseudoInv hg y] at hlt_min
        exact hg.2.1.lt_iff_gt.mp hlt_min
      rw [hpre]; exact isOpen_Ioi

theorem tnormPseudoInv_add_pseudoInv {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) (y₁ y₂ : ℝ≥0∞) :
    tnormPseudoInv g (g (tnormPseudoInv g y₁) + g (tnormPseudoInv g y₂)) =
      tnormPseudoInv g (y₁ + y₂) := by
  rw [apply_tnormPseudoInv hg y₁, apply_tnormPseudoInv hg y₂]
  rcases le_total (g 0) y₁ with h₁ | h₁
  · have hL : g 0 ≤ min y₁ (g 0) + min y₂ (g 0) := by rw [min_eq_right h₁]; exact le_self_add
    rw [tnormPseudoInv_eq_zero_of_ge hg hL,
      tnormPseudoInv_eq_zero_of_ge hg (h₁.trans le_self_add)]
  · rcases le_total (g 0) y₂ with h₂ | h₂
    · have hL : g 0 ≤ min y₁ (g 0) + min y₂ (g 0) := by rw [min_eq_right h₂]; exact le_add_self
      rw [tnormPseudoInv_eq_zero_of_ge hg hL,
        tnormPseudoInv_eq_zero_of_ge hg (h₂.trans le_add_self)]
    · rw [min_eq_left h₁, min_eq_left h₂]

theorem tnormPseudoInv_comp_orderIso {g : I → ℝ≥0∞} (hg : IsTNormGenerator g) (e : I ≃o I)
    (y : ℝ≥0∞) : tnormPseudoInv (g ∘ e) y = e.symm (tnormPseudoInv g y) := by
  have hge : IsTNormGenerator (g ∘ e) := hg.comp_orderIso e
  apply le_antisymm
  · rw [tnormPseudoInv_le_iff hge]
    change g (e (e.symm (tnormPseudoInv g y))) ≤ y
    rw [e.apply_symm_apply]
    exact apply_tnormPseudoInv_le hg y
  · rw [e.symm_apply_le, tnormPseudoInv_le_iff hg]
    exact apply_tnormPseudoInv_le hge y

/-- Duality between t-conorm and t-norm pseudo-inverses under `x ↦ 1 - x`. -/
theorem tconormPseudoInv_dual (g : I → ℝ≥0∞) (y : ℝ≥0∞) :
    tconormPseudoInv (fun x ↦ g (σ x)) y = σ (tnormPseudoInv g y) := by
  unfold tconormPseudoInv tnormPseudoInv
  by_cases hne : ({x : I | g x ≤ y}).Nonempty
  · have hne' : ({x : I | g (σ x) ≤ y}).Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨σ x, show g (σ (σ x)) ≤ y by simpa only [symm_symm] using Set.mem_ofPred.mp hx⟩
    apply le_antisymm
    · refine csSup_le hne' fun x hx ↦ ?_
      rw [← symm_symm x, symm_le_symm_iff]
      exact csInf_le (OrderBot.bddBelow _) hx
    · rw [← symm_symm (sSup {x : I | g (σ x) ≤ y}), symm_le_symm_iff]
      refine le_csInf hne fun x hx ↦ ?_
      rw [← symm_symm x, symm_le_symm_iff]
      exact le_csSup (OrderTop.bddAbove _)
        (show g (σ (σ x)) ≤ y by simpa only [symm_symm] using Set.mem_ofPred.mp hx)
  · have h1 : {x : I | g x ≤ y} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have h2 : {x : I | g (σ x) ≤ y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hne ⟨σ x, hx⟩
    rw [h1, h2]
    change sSup (∅ : Set I) = σ (sInf (∅ : Set I))
    rw [sSup_empty, sInf_empty]
    exact symm_one.symm

private lemma tconormPseudoInv_eq_symm_tnormPseudoInv (h : I → ℝ≥0∞) (y : ℝ≥0∞) :
    tconormPseudoInv h y = σ (tnormPseudoInv (fun x ↦ h (σ x)) y) := by
  have hrew : h = fun x ↦ (fun z ↦ h (σ z)) (σ x) := by funext x; simp only [symm_symm]
  conv_lhs => rw [hrew]
  exact tconormPseudoInv_dual (fun z ↦ h (σ z)) y

@[simp]
theorem tconormPseudoInv_zero {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) :
    tconormPseudoInv h 0 = 0 := by
  rw [tconormPseudoInv_eq_symm_tnormPseudoInv, tnormPseudoInv_zero hh.dual, symm_one]

theorem tconormPseudoInv_eq_one_of_ge {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) {y : ℝ≥0∞}
    (hy : h 1 ≤ y) : tconormPseudoInv h y = 1 := by
  rw [tconormPseudoInv_eq_symm_tnormPseudoInv,
    tnormPseudoInv_eq_zero_of_ge hh.dual (by simpa only [symm_zero] using hy), symm_zero]

@[simp]
theorem tconormPseudoInv_apply_self {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) (x : I) :
    tconormPseudoInv h (h x) = x := by
  rw [tconormPseudoInv_eq_symm_tnormPseudoInv]
  have hx : h x = (fun z ↦ h (σ z)) (σ x) := by simp only [symm_symm]
  rw [hx, tnormPseudoInv_apply_self hh.dual, symm_symm]

theorem apply_tconormPseudoInv {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) (y : ℝ≥0∞) :
    h (tconormPseudoInv h y) = min y (h 1) := by
  rw [tconormPseudoInv_eq_symm_tnormPseudoInv]
  simpa only [symm_zero] using apply_tnormPseudoInv hh.dual y

/-- Galois-type characterization: `x ≤ h^{(-1)}(y) ↔ h x ≤ y`. -/
theorem le_tconormPseudoInv_iff {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) {y : ℝ≥0∞} {x : I} :
    x ≤ tconormPseudoInv h y ↔ h x ≤ y := by
  rw [tconormPseudoInv_eq_symm_tnormPseudoInv, ← symm_symm x, symm_le_symm_iff,
    tnormPseudoInv_le_iff hh.dual]

theorem monotone_tconormPseudoInv {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) :
    Monotone (tconormPseudoInv h) := by
  intro y₁ y₂ hle
  rw [tconormPseudoInv_eq_symm_tnormPseudoInv, tconormPseudoInv_eq_symm_tnormPseudoInv,
    symm_le_symm_iff]
  exact antitone_tnormPseudoInv hh.dual hle

theorem continuous_tconormPseudoInv {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) :
    Continuous (tconormPseudoInv h) := by
  have hfn : tconormPseudoInv h = fun y ↦ σ (tnormPseudoInv (fun x ↦ h (σ x)) y) :=
    funext (tconormPseudoInv_eq_symm_tnormPseudoInv h)
  rw [hfn]
  exact continuous_symm.comp (continuous_tnormPseudoInv hh.dual)

theorem tconormPseudoInv_add_pseudoInv {h : I → ℝ≥0∞} (hh : IsTConormGenerator h) (y₁ y₂ : ℝ≥0∞) :
    tconormPseudoInv h (h (tconormPseudoInv h y₁) + h (tconormPseudoInv h y₂)) =
      tconormPseudoInv h (y₁ + y₂) := by
  simp only [tconormPseudoInv_eq_symm_tnormPseudoInv]
  exact congrArg σ (tnormPseudoInv_add_pseudoInv hh.dual y₁ y₂)

/-! ### Theorem 1 (Repaired), Remark 1, and Note 1 -/

private lemma isTNormGenerator_negLogUnit : IsTNormGenerator ProbabilityTheory.negLogUnit :=
  ⟨ProbabilityTheory.continuous_negLogUnit, ProbabilityTheory.strictAnti_negLogUnit,
   ProbabilityTheory.negLogUnit_one⟩

private lemma tnormPseudoInv_negLogUnit (y : ℝ≥0∞) :
    tnormPseudoInv ProbabilityTheory.negLogUnit y = ProbabilityTheory.expNegUnit y := by
  conv_lhs => rw [← ProbabilityTheory.negLogUnit_expNegUnit y]
  exact tnormPseudoInv_apply_self isTNormGenerator_negLogUnit _

private lemma product_eq_expNegUnit_add (x y : I) :
    TNorm.product x y =
      ProbabilityTheory.expNegUnit
        (ProbabilityTheory.negLogUnit x + ProbabilityTheory.negLogUnit y) := by
  have h := congrFun (congrFun (ProbabilityTheory.tconormDual_tnormDual (⇑TNorm.product)) x) y
  rw [ProbabilityTheory.tnormDual_product, ProbabilityTheory.tconormDual_def,
    ProbabilityTheory.tconormAdd_def] at h
  exact h.symm

private noncomputable def lukasiewiczGen (x : I) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - (x : ℝ))

private lemma isTNormGenerator_lukasiewiczGen : IsTNormGenerator lukasiewiczGen := by
  refine ⟨ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val), ?_, ?_⟩
  · intro x y hxy
    have hlt : (1 : ℝ) - (y : ℝ) < 1 - (x : ℝ) :=
      sub_lt_sub_left (Subtype.coe_lt_coe.mpr hxy) 1
    have hpos : (0 : ℝ) < 1 - (x : ℝ) := by
      have : (x : ℝ) < 1 := lt_of_lt_of_le (Subtype.coe_lt_coe.mpr hxy) y.2.2
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
  · simp [lukasiewiczGen]

private lemma lukasiewicz_eq_pseudoInv_add (x y : I) :
    TNorm.lukasiewicz x y =
      tnormPseudoInv lukasiewiczGen (lukasiewiczGen x + lukasiewiczGen y) := by
  have hx0 : (0 : ℝ) ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
  have hy0 : (0 : ℝ) ≤ 1 - (y : ℝ) := sub_nonneg.mpr y.2.2
  have hsum : lukasiewiczGen x + lukasiewiczGen y = ENNReal.ofReal (2 - (x : ℝ) - (y : ℝ)) := by
    unfold lukasiewiczGen
    rw [← ENNReal.ofReal_add hx0 hy0]
    ring_nf
  by_cases hle : (x : ℝ) + (y : ℝ) ≤ 1
  · have hge : lukasiewiczGen 0 ≤ lukasiewiczGen x + lukasiewiczGen y := by
      rw [hsum]
      unfold lukasiewiczGen
      apply ENNReal.ofReal_le_ofReal
      rw [Set.Icc.coe_zero, sub_zero]
      linarith
    rw [tnormPseudoInv_eq_zero_of_ge isTNormGenerator_lukasiewiczGen hge]
    apply Subtype.ext
    rw [TNorm.coe_lukasiewicz, Set.Icc.coe_zero, max_eq_left]
    linarith
  · push Not at hle
    have hgen : lukasiewiczGen (TNorm.lukasiewicz x y) = lukasiewiczGen x + lukasiewiczGen y := by
      rw [hsum]
      unfold lukasiewiczGen
      rw [TNorm.coe_lukasiewicz, max_eq_right (by linarith)]
      ring_nf
    rw [← hgen, tnormPseudoInv_apply_self isTNormGenerator_lukasiewiczGen]

/-- Theorem 1 (repaired, Klement–Mesiar–Pap 2004, `Paperlatex.tex:274-282`): a t-norm `T` is
continuous and Archimedean (in the standard sense `T x x < x` on `(0, 1)`) if and only if it
admits a continuous additive generator `g : [0, 1] → [0, ∞]` with `g 1 = 0`. -/
theorem theorem1_continuous_archimedean_iff_exists_generator (T : TNorm) :
    (Continuous (Function.uncurry (⇑T)) ∧ IsArchimedeanTNorm T) ↔
      ∃ g : I → ℝ≥0∞, IsTNormGenerator g ∧
        ∀ x y : I, T x y = tnormPseudoInv g (g x + g y) := by
  constructor
  · rintro ⟨hcont, harch⟩
    have hNo : ∀ x : I, 0 < x → x < 1 → T x x ≠ x := fun x h0 h1 ↦ (harch x h0 h1).ne
    rcases ProbabilityTheory.ling_mostert_shields_tnorm T.isTNorm hcont hNo with hprod | hluk
    · rcases ProbabilityTheory.orderedOpIso_iff.mp hprod with ⟨e, he⟩
      rw [ProbabilityTheory.isOrderedOpIso_iff] at he
      refine ⟨ProbabilityTheory.negLogUnit ∘ e, isTNormGenerator_negLogUnit.comp_orderIso e, ?_⟩
      intro x y
      rw [tnormPseudoInv_comp_orderIso isTNormGenerator_negLogUnit e, tnormPseudoInv_negLogUnit]
      simp only [Function.comp_apply]
      rw [← product_eq_expNegUnit_add, ← he x y, e.symm_apply_apply]
    · rcases ProbabilityTheory.orderedOpIso_iff.mp hluk with ⟨e, he⟩
      rw [ProbabilityTheory.isOrderedOpIso_iff] at he
      refine ⟨lukasiewiczGen ∘ e, isTNormGenerator_lukasiewiczGen.comp_orderIso e, ?_⟩
      intro x y
      rw [tnormPseudoInv_comp_orderIso isTNormGenerator_lukasiewiczGen e]
      simp only [Function.comp_apply]
      rw [← lukasiewicz_eq_pseudoInv_add, ← he x y, e.symm_apply_apply]
  · rintro ⟨g, hg, hT⟩
    refine ⟨?_, ?_⟩
    · have hfn : Function.uncurry (⇑T) = fun p : I × I ↦ tnormPseudoInv g (g p.1 + g p.2) := by
        funext ⟨x, y⟩; exact hT x y
      rw [hfn]
      exact (continuous_tnormPseudoInv hg).comp
        ((hg.1.comp continuous_fst).add (hg.1.comp continuous_snd))
    · intro x h0 h1
      rw [hT x x]
      have hgx_pos : 0 < g x := by rw [← hg.2.2]; exact hg.2.1 h1
      have hgx_lt : g x < g 0 := hg.2.1 h0
      have hgx_ne_top : g x ≠ ⊤ := (lt_of_lt_of_le hgx_lt le_top).ne
      have hadd : g x < g x + g x := ENNReal.lt_add_right hgx_ne_top hgx_pos.ne'
      have hmin : g x < min (g x + g x) (g 0) := lt_min hadd hgx_lt
      rw [← apply_tnormPseudoInv hg (g x + g x)] at hmin
      exact hg.2.1.lt_iff_gt.mp hmin

/-- Remark 1 (`Paperlatex.tex:284-296`): the dual t-conorm `T.toSNorm` of a continuous
Archimedean t-norm `T` generated by `g` is continuous and Archimedean, and is generated by the
dual additive generator `h(x) = g(1 - x)`. -/
theorem remark1_dual_tconorm_generator (T : TNorm) {g : I → ℝ≥0∞} (hg : IsTNormGenerator g)
    (hT : ∀ x y : I, T x y = tnormPseudoInv g (g x + g y)) :
    Continuous (Function.uncurry (⇑T.toSNorm)) ∧
      IsArchimedeanSNorm T.toSNorm ∧
      IsTConormGenerator (fun x ↦ g (σ x)) ∧
      ∀ x y : I, T.toSNorm x y = tconormPseudoInv (fun x ↦ g (σ x)) (g (σ x) + g (σ y)) := by
  have ⟨hcontT, harchT⟩ :=
    (theorem1_continuous_archimedean_iff_exists_generator T).mpr ⟨g, hg, hT⟩
  refine ⟨?_, ?_, hg.dual, fun x y ↦ ?_⟩
  · have hfn : Function.uncurry (⇑T.toSNorm) =
        fun p : I × I ↦ σ (Function.uncurry (⇑T) (σ p.1, σ p.2)) := by
      funext ⟨x, y⟩; exact TNorm.toSNorm_apply T x y
    rw [hfn]
    exact continuous_symm.comp
      (hcontT.comp ((continuous_symm.comp continuous_fst).prodMk
        (continuous_symm.comp continuous_snd)))
  · intro x h0 h1
    rw [TNorm.toSNorm_apply]
    have h0' : (0 : I) < σ x := by rw [← symm_one]; exact strictAnti_symm h1
    have h1' : σ x < 1 := by rw [← symm_zero]; exact strictAnti_symm h0
    simpa only [symm_symm] using strictAnti_symm (harchT (σ x) h0' h1')
  · rw [TNorm.toSNorm_apply, hT (σ x) (σ y), tconormPseudoInv_dual]

/-- Note 1, Part (a) (`Paperlatex.tex:253-254`): the Gödel minimum t-norm is continuous and
satisfies the weak inequality `T x x ≤ x` for all `x ∈ [0, 1]`. -/
theorem godel_continuous_and_diag_le :
    Continuous (Function.uncurry (⇑TNorm.godel)) ∧ ∀ x : I, TNorm.godel x x ≤ x :=
  ⟨TNorm.continuous_godel, fun x ↦ by simp [TNorm.godel_apply]⟩

/-- Note 1, Part (a) (`Paperlatex.tex:253-254, 274-282`): the Gödel minimum t-norm does not
admit any continuous additive generator, refuting the paper's weak `τ(x, x) ≤ x` definition of
Archimedean t-norm in Theorem 1. -/
theorem godel_not_exists_additiveGenerator :
    ¬ ∃ g : I → ℝ≥0∞, IsTNormGenerator g ∧
      ∀ x y : I, TNorm.godel x y = tnormPseudoInv g (g x + g y) := by
  intro hex
  have ⟨_, harch⟩ :=
    (theorem1_continuous_archimedean_iff_exists_generator TNorm.godel).mpr hex
  have h0 : (0 : I) < halfUnitInterval := by
    change (0 : ℝ) < (halfUnitInterval : ℝ); rw [coe_halfUnitInterval]; norm_num
  have h1 : halfUnitInterval < 1 := by
    change (halfUnitInterval : ℝ) < 1; rw [coe_halfUnitInterval]; norm_num
  have hlt := harch halfUnitInterval h0 h1
  rw [TNorm.godel_apply, min_self] at hlt
  exact lt_irrefl _ hlt

/-- Note 1, Part (b) (`Paperlatex.tex:274-282`): every continuous additive generator of the
Łukasiewicz t-norm satisfies `g 0 < ∞` (nilpotent case), showing that the pseudo-inverse
`g^{(-1)}` cannot be replaced by a literal set-theoretic inverse `g⁻¹` when `g x + g y > g 0`. -/
theorem lukasiewicz_generator_zero_lt_top {g : I → ℝ≥0∞} (hg : IsTNormGenerator g)
    (hL : ∀ x y : I, TNorm.lukasiewicz x y = tnormPseudoInv g (g x + g y)) : g 0 < ⊤ := by
  have hhalf_zero : TNorm.lukasiewicz halfUnitInterval halfUnitInterval = 0 := by
    apply Subtype.ext
    rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval, Set.Icc.coe_zero]
    norm_num
  have hp : tnormPseudoInv g (g halfUnitInterval + g halfUnitInterval) = 0 := by
    rw [← hL, hhalf_zero]
  have hle : g 0 ≤ g halfUnitInterval + g halfUnitInterval := by
    have hmin := apply_tnormPseudoInv hg (g halfUnitInterval + g halfUnitInterval)
    rw [hp] at hmin
    exact min_eq_right_iff.mp hmin.symm
  have h0 : (0 : I) < halfUnitInterval := by
    change (0 : ℝ) < (halfUnitInterval : ℝ); rw [coe_halfUnitInterval]; norm_num
  have hlt_top : g halfUnitInterval < ⊤ := lt_of_lt_of_le (hg.2.1 h0) le_top
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hlt_top, hlt_top⟩)

/-! ### Unified `ArchimedeanGenerator` Interface and Algebraic Specialization -/

/-- A continuous additive generator `Z : [0, 1] → [0, ∞]` of either an Archimedean t-norm or an
Archimedean t-conorm, used uniformly for the radius aggregation operator `Z` in Sections 3–4. -/
structure ArchimedeanGenerator where
  /-- Underlying continuous monotone/antitone generator map `[0, 1] → [0, ∞]`. -/
  toFun : I → ℝ≥0∞
  /-- Either a t-norm generator or a t-conorm generator. -/
  isTNormOrTConorm : IsTNormGenerator toFun ∨ IsTConormGenerator toFun

/-- Pseudo-inverse `Z^{(-1)} : [0, ∞] → [0, 1]` dispatching to `tnormPseudoInv` or
`tconormPseudoInv` according to whether `Z` is a t-norm or t-conorm generator. -/
noncomputable def ArchimedeanGenerator.pseudoInv (Z : ArchimedeanGenerator) (y : ℝ≥0∞) : I :=
  @ite I (IsTNormGenerator Z.toFun) (Classical.propDecidable _)
    (tnormPseudoInv Z.toFun y) (tconormPseudoInv Z.toFun y)

theorem ArchimedeanGenerator.pseudoInv_of_isTNormGenerator (Z : ArchimedeanGenerator)
    (hg : IsTNormGenerator Z.toFun) (y : ℝ≥0∞) :
    Z.pseudoInv y = tnormPseudoInv Z.toFun y := by
  unfold ArchimedeanGenerator.pseudoInv
  split_ifs
  rfl

theorem ArchimedeanGenerator.pseudoInv_of_isTConormGenerator (Z : ArchimedeanGenerator)
    (hh : IsTConormGenerator Z.toFun) (y : ℝ≥0∞) :
    Z.pseudoInv y = tconormPseudoInv Z.toFun y := by
  unfold ArchimedeanGenerator.pseudoInv
  split_ifs with h
  · exact (h.not_isTConormGenerator hh).elim
  · rfl

/-- Neutral element `Z^{(-1)}(0)` (`1` for t-norm generators, `0` for t-conorm generators). -/
noncomputable def ArchimedeanGenerator.id (Z : ArchimedeanGenerator) : I :=
  Z.pseudoInv 0

theorem ArchimedeanGenerator.id_def (Z : ArchimedeanGenerator) :
    Z.id = Z.pseudoInv 0 := by rfl

/-- Binary Archimedean operation `r₁ ⊕_Z r₂ = Z^{(-1)}(Z(r₁) + Z(r₂))`. -/
noncomputable def ArchimedeanGenerator.op (Z : ArchimedeanGenerator) (r₁ r₂ : I) : I :=
  Z.pseudoInv (Z.toFun r₁ + Z.toFun r₂)

theorem ArchimedeanGenerator.op_def (Z : ArchimedeanGenerator) (r₁ r₂ : I) :
    Z.op r₁ r₂ = Z.pseudoInv (Z.toFun r₁ + Z.toFun r₂) := by rfl

/-- Scalar action `c ⊙_Z r = Z^{(-1)}(c · Z(r))` for `c : ℝ` (clamped at `0` via `ofReal`). -/
noncomputable def ArchimedeanGenerator.scale (Z : ArchimedeanGenerator) (c : ℝ) (r : I) : I :=
  Z.pseudoInv (ENNReal.ofReal c * Z.toFun r)

theorem ArchimedeanGenerator.scale_def (Z : ArchimedeanGenerator) (c : ℝ) (r : I) :
    Z.scale c r = Z.pseudoInv (ENNReal.ofReal c * Z.toFun r) := by rfl

@[simp]
theorem ArchimedeanGenerator.pseudoInv_apply_self (Z : ArchimedeanGenerator) (r : I) :
    Z.pseudoInv (Z.toFun r) = r := by
  rcases Z.isTNormOrTConorm with hg | hh
  · rw [Z.pseudoInv_of_isTNormGenerator hg, tnormPseudoInv_apply_self hg]
  · rw [Z.pseudoInv_of_isTConormGenerator hh, tconormPseudoInv_apply_self hh]

theorem ArchimedeanGenerator.continuous_pseudoInv (Z : ArchimedeanGenerator) :
    Continuous Z.pseudoInv := by
  rcases Z.isTNormOrTConorm with hg | hh
  · rw [show Z.pseudoInv = tnormPseudoInv Z.toFun from funext (Z.pseudoInv_of_isTNormGenerator hg)]
    exact continuous_tnormPseudoInv hg
  · rw [show Z.pseudoInv = tconormPseudoInv Z.toFun from
      funext (Z.pseudoInv_of_isTConormGenerator hh)]
    exact continuous_tconormPseudoInv hh

theorem ArchimedeanGenerator.op_comm (Z : ArchimedeanGenerator) (r₁ r₂ : I) :
    Z.op r₁ r₂ = Z.op r₂ r₁ := by
  simp only [ArchimedeanGenerator.op_def, add_comm]

theorem ArchimedeanGenerator.op_pseudoInv (Z : ArchimedeanGenerator) (y₁ y₂ : ℝ≥0∞) :
    Z.op (Z.pseudoInv y₁) (Z.pseudoInv y₂) = Z.pseudoInv (y₁ + y₂) := by
  rw [ArchimedeanGenerator.op_def]
  rcases Z.isTNormOrTConorm with hg | hh
  · simp only [Z.pseudoInv_of_isTNormGenerator hg]
    exact tnormPseudoInv_add_pseudoInv hg y₁ y₂
  · simp only [Z.pseudoInv_of_isTConormGenerator hh]
    exact tconormPseudoInv_add_pseudoInv hh y₁ y₂

theorem ArchimedeanGenerator.op_assoc (Z : ArchimedeanGenerator) (r₁ r₂ r₃ : I) :
    Z.op (Z.op r₁ r₂) r₃ = Z.op r₁ (Z.op r₂ r₃) := by
  calc Z.op (Z.op r₁ r₂) r₃
      = Z.op (Z.pseudoInv (Z.toFun r₁ + Z.toFun r₂)) (Z.pseudoInv (Z.toFun r₃)) := by
          rw [Z.op_def r₁ r₂, Z.pseudoInv_apply_self]
    _ = Z.pseudoInv ((Z.toFun r₁ + Z.toFun r₂) + Z.toFun r₃) := Z.op_pseudoInv _ _
    _ = Z.pseudoInv (Z.toFun r₁ + (Z.toFun r₂ + Z.toFun r₃)) := by rw [add_assoc]
    _ = Z.op (Z.pseudoInv (Z.toFun r₁)) (Z.pseudoInv (Z.toFun r₂ + Z.toFun r₃)) :=
          (Z.op_pseudoInv _ _).symm
    _ = Z.op r₁ (Z.op r₂ r₃) := by rw [Z.pseudoInv_apply_self, ← Z.op_def r₂ r₃]

instance ArchimedeanGenerator.instCommutativeOp (Z : ArchimedeanGenerator) :
    Std.Commutative Z.op :=
  ⟨Z.op_comm⟩

instance ArchimedeanGenerator.instAssociativeOp (Z : ArchimedeanGenerator) :
    Std.Associative Z.op :=
  ⟨Z.op_assoc⟩

@[simp]
theorem ArchimedeanGenerator.op_id_left (Z : ArchimedeanGenerator) (r : I) :
    Z.op Z.id r = r := by
  rw [ArchimedeanGenerator.id_def, ← Z.pseudoInv_apply_self r, Z.op_pseudoInv, zero_add,
    Z.pseudoInv_apply_self]

@[simp]
theorem ArchimedeanGenerator.op_id_right (Z : ArchimedeanGenerator) (r : I) :
    Z.op r Z.id = r := by
  rw [Z.op_comm, Z.op_id_left]

@[simp]
theorem ArchimedeanGenerator.scale_zero (Z : ArchimedeanGenerator) (r : I) :
    Z.scale 0 r = Z.id := by
  rw [ArchimedeanGenerator.scale_def, ArchimedeanGenerator.id_def, ENNReal.ofReal_zero, zero_mul]

@[simp]
theorem ArchimedeanGenerator.scale_one (Z : ArchimedeanGenerator) (r : I) :
    Z.scale 1 r = r := by
  rw [ArchimedeanGenerator.scale_def, ENNReal.ofReal_one, one_mul, Z.pseudoInv_apply_self]

theorem ArchimedeanGenerator.scale_add (Z : ArchimedeanGenerator) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (r : I) : Z.op (Z.scale a r) (Z.scale b r) = Z.scale (a + b) r := by
  rw [ArchimedeanGenerator.scale_def, ArchimedeanGenerator.scale_def,
    ArchimedeanGenerator.scale_def, Z.op_pseudoInv, ← add_mul, ENNReal.ofReal_add ha hb]

theorem ArchimedeanGenerator.scale_op_of_strict (Z : ArchimedeanGenerator)
    (hstrict : Z.toFun 0 = ⊤ ∨ Z.toFun 1 = ⊤) (c : ℝ) (r₁ r₂ : I) :
    Z.scale c (Z.op r₁ r₂) = Z.op (Z.scale c r₁) (Z.scale c r₂) := by
  have hinv : ∀ y : ℝ≥0∞, Z.toFun (Z.pseudoInv y) = y := by
    intro y
    rcases Z.isTNormOrTConorm with hg | hh
    · have h0 : Z.toFun 0 = ⊤ :=
        hstrict.resolve_right fun h1 ↦ ENNReal.zero_ne_top (hg.2.2.symm.trans h1)
      rw [Z.pseudoInv_of_isTNormGenerator hg, apply_tnormPseudoInv hg, h0, min_top_right]
    · have h1 : Z.toFun 1 = ⊤ :=
        hstrict.resolve_left fun h0 ↦ ENNReal.zero_ne_top (hh.2.2.symm.trans h0)
      rw [Z.pseudoInv_of_isTConormGenerator hh, apply_tconormPseudoInv hh, h1, min_top_right]
  rw [ArchimedeanGenerator.scale_def, ArchimedeanGenerator.op_def, hinv, mul_add,
    ← Z.op_pseudoInv, ← ArchimedeanGenerator.scale_def, ← ArchimedeanGenerator.scale_def]

theorem ArchimedeanGenerator.fold_op_scale {ι : Type*} (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (r : ι → I) :
    s.fold Z.op Z.id (fun i ↦ Z.scale (ω i) (r i)) =
      Z.pseudoInv (∑ i ∈ s, ENNReal.ofReal (ω i) * Z.toFun (r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.fold_empty, Finset.sum_empty, ArchimedeanGenerator.id_def]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ih, ArchimedeanGenerator.scale_def, Z.op_pseudoInv,
      Finset.sum_insert ha]

/-- The strict algebraic (product) t-norm generator `g(x) = -log x`. -/
noncomputable def algebraicTNormGen : ArchimedeanGenerator where
  toFun := ProbabilityTheory.negLogUnit
  isTNormOrTConorm := Or.inl isTNormGenerator_negLogUnit

@[simp]
theorem algebraicTNormGen_toFun (r : I) :
    algebraicTNormGen.toFun r = ProbabilityTheory.negLogUnit r := by rfl

@[simp]
theorem algebraicTNormGen_pseudoInv (y : ℝ≥0∞) :
    algebraicTNormGen.pseudoInv y = ProbabilityTheory.expNegUnit y := by
  rw [algebraicTNormGen.pseudoInv_of_isTNormGenerator isTNormGenerator_negLogUnit]
  exact tnormPseudoInv_negLogUnit y

@[simp]
theorem algebraicTNormGen_id : algebraicTNormGen.id = 1 := by
  rw [ArchimedeanGenerator.id_def, algebraicTNormGen_pseudoInv, ProbabilityTheory.expNegUnit_zero]

theorem algebraicTNormGen_op (r₁ r₂ : I) :
    (algebraicTNormGen.op r₁ r₂ : ℝ) = (r₁ : ℝ) * (r₂ : ℝ) := by
  rw [ArchimedeanGenerator.op_def, algebraicTNormGen_pseudoInv, algebraicTNormGen_toFun,
    algebraicTNormGen_toFun, ← product_eq_expNegUnit_add, TNorm.coe_product]

theorem algebraicTNormGen_scale {c : ℝ} (hc : 0 ≤ c) (r : I) :
    (algebraicTNormGen.scale c r : ℝ) = (r : ℝ) ^ c := by
  rw [ArchimedeanGenerator.scale_def, algebraicTNormGen_pseudoInv, algebraicTNormGen_toFun]
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [ProbabilityTheory.expNegUnit_zero]
  · by_cases hr : r = 0
    · subst hr
      rw [ProbabilityTheory.negLogUnit_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne',
        ProbabilityTheory.expNegUnit_top, Set.Icc.coe_zero, Real.zero_rpow hc_pos.ne']
    · have hr_pos : (0 : ℝ) < (r : ℝ) :=
        lt_of_le_of_ne r.2.1 (fun h ↦ hr (Subtype.ext h.symm))
      have hlog : 0 ≤ -Real.log (r : ℝ) := neg_nonneg.mpr (Real.log_nonpos r.2.1 r.2.2)
      rw [ProbabilityTheory.negLogUnit_of_ne_zero hr, ← ENNReal.ofReal_mul hc_pos.le,
        ProbabilityTheory.expNegUnit_of_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hc_pos.le hlog), Real.rpow_def_of_pos hr_pos]
      congr 1
      ring

theorem algebraicTNormGen_fold_eq_prod {ι : Type*} (s : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ s, 0 ≤ ω i) (r : ι → I) :
    ((s.fold algebraicTNormGen.op algebraicTNormGen.id
      (fun i ↦ algebraicTNormGen.scale (ω i) (r i)) : I) : ℝ) =
      ∏ i ∈ s, (r i : ℝ) ^ (ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.fold_empty, Finset.prod_empty, algebraicTNormGen_id, Set.Icc.coe_one]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, algebraicTNormGen_op,
      algebraicTNormGen_scale (hω a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hω i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

end Papers.arxiv_2510_15605
