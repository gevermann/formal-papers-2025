module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "Proximal and Descriptive Topological Rings: Structure and Properties",
arXiv:2509.01466 (arXiv:2509.01466v1), https://arxiv.org/abs/2509.01466v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_01466.ProximalFieldAndModule
public import PaperLib.Topology.Proximity.Descriptive
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Descriptive Rings, Ribbon Complex Example, Descriptive Fields, and Descriptive Modules

Formalization of Section 2 descriptive preliminaries (descriptive proximity spaces, descriptive
continuity, descriptive homeomorphisms, and descriptive additive groups) and Subsection 3.2
(descriptive rings, the 4-element ribbon-complex Boolean ring $\mathcal{K} = \{0, \mathrm{rbA},
\mathrm{rbB}, 1\}$ with feature probe $\beta$, descriptive homeomorphisms of translations and
unit multiplications, closedness preservation, direct products, descriptive fields, and
descriptive modules) of Maram Almahariq, *Proximal and Descriptive Topological Rings: Structure and
Properties*, `arXiv:2509.01466v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2509_01466.descriptive`, `Papers.arxiv_2509_01466.IsDescriptiveContinuous`,
  `Papers.arxiv_2509_01466.IsDescriptiveHomeomorph`,
  `Papers.arxiv_2509_01466.IsDescriptiveAddGroup`,
  `Papers.arxiv_2509_01466.IsDescriptiveAddGroup.finite_range`: descriptive proximity induced by
  a probe function $\Phi : X \to Q$ (aliased to `CechProximity.ofFeature`), descriptively
  continuous maps, descriptive homeomorphisms, descriptive additive groups, and the finiteness of
  the range of any descriptive additive group probe (`Section 2`, `lines 162, 172`).
- `Papers.arxiv_2509_01466.IsDescriptiveRing`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.finite_range`,
  `Papers.arxiv_2509_01466.isDescriptiveRing_of_congruence_of_finiteRange`,
  `Papers.arxiv_2509_01466.isDescriptiveRing_iff_congruence_and_finiteRange`,
  `Papers.arxiv_2509_01466.isDescriptiveRing_of_injective_of_finite`: descriptive ring structure
  (`Definition 8`) and its complete characterization via fiber congruences with finite probe range.
- `Papers.arxiv_2509_01466.RibbonComplex`,
  `Papers.arxiv_2509_01466.RibbonComplex.instCommRing`,
  `Papers.arxiv_2509_01466.RibbonComplex.beta`,
  `Papers.arxiv_2509_01466.RibbonComplex.not_rel_descriptive_rbA_rbB`,
  `Papers.arxiv_2509_01466.RibbonComplex.isDescriptiveRing_of_injective`,
  `Papers.arxiv_2509_01466.RibbonComplex.isDescriptiveRing_beta`: the 4-element ribbon-complex
  Boolean ring $\mathcal{K} = \{0, \mathrm{rbA}, \mathrm{rbB}, 1\}$ (`Example 3`, `Figure 1`), its
  symmetric-difference addition and intersection multiplication, probe function $\beta$
  ($\beta(\mathrm{rbA}) = 4$, $\beta(\mathrm{rbB}) = 5$), non-proximity of $\{\mathrm{rbA}\}$
  and $\{\mathrm{rbB}\}$, and descriptive ring verification.
- `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_addRight`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_addLeft`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_mulLeft`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.isDescriptiveHomeomorph_mulRight`: descriptive
  homeomorphisms of translations and unit multiplications (`Lemma 4`).
- `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setAdd_singleton_left`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setSub_singleton_left`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setMul_singleton_left`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.isClosed_setMul_singleton_right`: preservation of
  closed sets in `(R, τ_{ζ_Φ})` (`Proposition 7`).
- `Papers.arxiv_2509_01466.IsDescriptiveRing.pi_cech`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.prod`,
  `Papers.arxiv_2509_01466.IsDescriptiveRing.pi`: direct products of descriptive rings
  (`Proposition 8`), unconditional for any finite family without extra finiteness assumptions.
- `Papers.arxiv_2509_01466.IsDescriptiveField`,
  `Papers.arxiv_2509_01466.isDescriptiveField_of_injective_of_finite`,
  `Papers.arxiv_2509_01466.isDescriptiveField_zmod_two`: descriptive field structure
  (`Definition 9`) and canonical witness on $\mathbb{Z}/2\mathbb{Z}$.
- `Papers.arxiv_2509_01466.IsDescriptiveModule`,
  `Papers.arxiv_2509_01466.IsDescriptiveModule.isDescriptiveContinuous_smulRight`,
  `Papers.arxiv_2509_01466.IsDescriptiveModule.isDescriptiveHomeomorph_smulLeft`,
  `Papers.arxiv_2509_01466.IsDescriptiveModule.pi_cech`,
  `Papers.arxiv_2509_01466.IsDescriptiveModule.pi`,
  `Papers.arxiv_2509_01466.RibbonComplex.isDescriptiveModule_beta`: descriptive module structure
  (`Definition 10`), scalar-multiplication properties, product closure, and canonical witness on
  the ribbon-complex ring.

## Source correspondence

- `main.tex` (`arXiv:2509.01466v1`):
  - Section 2 (`lines 162, 172`): `descriptive`, `IsDescriptiveContinuous`,
    `IsDescriptiveHomeomorph`, `IsDescriptiveAddGroup`, `IsDescriptiveAddGroup.finite_range`.
  - Subsection 3.2, Definition 8 (`lines 428–440`): `IsDescriptiveRing`,
    `IsDescriptiveRing.finite_range`, `isDescriptiveRing_of_congruence_of_finiteRange`,
    `isDescriptiveRing_iff_congruence_and_finiteRange`.
  - Subsection 3.2, Example 3 (`lines 442–494`, `Figure 1` `\label{fig:Ribbon complex}`):
    `RibbonComplex`, `RibbonComplex.instCommRing`, `RibbonComplex.beta`, `RibbonComplex.beta_rbA`,
    `RibbonComplex.beta_rbB`, `RibbonComplex.not_rel_descriptive_rbA_rbB`,
    `RibbonComplex.isDescriptiveRing_of_injective`, `RibbonComplex.isDescriptiveRing_beta`.
  - Subsection 3.2, Lemma 4 (`lines 498–510`):
    `IsDescriptiveRing.isDescriptiveHomeomorph_addRight`,
    `IsDescriptiveRing.isDescriptiveHomeomorph_addLeft`,
    `IsDescriptiveRing.isDescriptiveHomeomorph_mulLeft`,
    `IsDescriptiveRing.isDescriptiveHomeomorph_mulRight`.
  - Subsection 3.2, Proposition 7 (`lines 511–520`):
    `IsDescriptiveRing.isClosed_setAdd_singleton_left`,
    `IsDescriptiveRing.isClosed_setSub_singleton_left`,
    `IsDescriptiveRing.isClosed_setMul_singleton_left`,
    `IsDescriptiveRing.isClosed_setMul_singleton_right`.
  - Subsection 3.2, Proposition 8 (`lines 522–524`): `IsDescriptiveRing.pi_cech`,
    `IsDescriptiveRing.prod`, `IsDescriptiveRing.pi`.
  - Subsection 3.2, Definition 9 (`lines 526–534`): `IsDescriptiveField`,
    `IsDescriptiveField.isDescriptiveHomeomorph_invSubtype`, `isDescriptiveField_zmod_two`.
  - Subsection 3.2, Definition 10 (`lines 535–547`): `IsDescriptiveModule`,
    `IsDescriptiveModule.isDescriptiveContinuous_smulRight`,
    `IsDescriptiveModule.isDescriptiveHomeomorph_smulLeft`, `IsDescriptiveModule.pi_cech`,
    `IsDescriptiveModule.pi`, `RibbonComplex.isDescriptiveModule_beta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01466

open Set CechProximity

/-! ### Descriptive proximity spaces, continuity, and groups (Section 2, lines 162, 172) -/

section DescriptiveBasics

/-- The **descriptive Čech proximity** `ζ_Φ` on `X` induced by a feature probe function
`Φ : X → Q`, declaring `A` and `B` descriptively near iff `Φ '' A` and `Φ '' B` intersect.
This is a transparent alias for `CechProximity.ofFeature`. -/
abbrev descriptive {X Q : Type*} (Φ : X → Q) : CechProximity X :=
  CechProximity.ofFeature Φ

/-- Definitional unfolding of `descriptive`. -/
lemma descriptive_def {X Q : Type*} (Φ : X → Q) :
    descriptive Φ = CechProximity.ofFeature Φ := rfl

/-- Characterization of the descriptive proximity relation `(descriptive Φ).Rel A B`. -/
lemma rel_descriptive_iff {X Q : Type*} {Φ : X → Q} {A B : Set X} :
    (descriptive Φ).Rel A B ↔ (Φ '' A ∩ Φ '' B).Nonempty :=
  CechProximity.rel_ofFeature_iff

/-- Singleton descriptive proximity `{x} ζ_Φ {y}` holds iff `Φ x = Φ y`. -/
lemma rel_descriptive_singleton_iff {X Q : Type*} {Φ : X → Q} {x y : X} :
    (descriptive Φ).Rel {x} {y} ↔ Φ x = Φ y :=
  CechProximity.rel_ofFeature_singleton_iff

/-- A map `f : X → Y` between descriptive spaces `(X, ΦX)` and `(Y, ΦY)` is **descriptively
continuous** (`des.con`) if it is proximally continuous with respect to `descriptive ΦX` and
`descriptive ΦY`. -/
def IsDescriptiveContinuous {X Y Q₁ Q₂ : Type*} (ΦX : X → Q₁) (ΦY : Y → Q₂)
    (f : X → Y) : Prop :=
  (descriptive ΦX).IsProximalContinuous (descriptive ΦY) f

/-- Definitional unfolding of `IsDescriptiveContinuous`. -/
lemma isDescriptiveContinuous_def {X Y Q₁ Q₂ : Type*} (ΦX : X → Q₁) (ΦY : Y → Q₂)
    (f : X → Y) :
    IsDescriptiveContinuous ΦX ΦY f =
      (descriptive ΦX).IsProximalContinuous (descriptive ΦY) f := by rfl

/-- Characterization of `IsDescriptiveContinuous`. -/
@[simp, grind =]
lemma isDescriptiveContinuous_iff {X Y Q₁ Q₂ : Type*} {ΦX : X → Q₁} {ΦY : Y → Q₂}
    {f : X → Y} :
    IsDescriptiveContinuous ΦX ΦY f ↔
      (descriptive ΦX).IsProximalContinuous (descriptive ΦY) f := by rfl

/-- Pointwise fiber characterization of descriptive continuity: `f` is descriptively continuous
iff `ΦX x₁ = ΦX x₂ → ΦY (f x₁) = ΦY (f x₂)`. -/
theorem isDescriptiveContinuous_iff_forall {X Y Q₁ Q₂ : Type*} {ΦX : X → Q₁} {ΦY : Y → Q₂}
    {f : X → Y} :
    IsDescriptiveContinuous ΦX ΦY f ↔
      ∀ x₁ x₂ : X, ΦX x₁ = ΦX x₂ → ΦY (f x₁) = ΦY (f x₂) :=
  CechProximity.isProximalContinuous_ofFeature_iff_forall_eq ΦX ΦY f

/-- A map `f : X → Y` between descriptive spaces `(X, ΦX)` and `(Y, ΦY)` is a **descriptive
homeomorphism** (`des.homo`) if it is a proximal homeomorphism with respect to `descriptive ΦX`
and `descriptive ΦY`. -/
def IsDescriptiveHomeomorph {X Y Q₁ Q₂ : Type*} (ΦX : X → Q₁) (ΦY : Y → Q₂)
    (f : X → Y) : Prop :=
  (descriptive ΦX).IsProximalHomeomorph (descriptive ΦY) f

/-- Definitional unfolding of `IsDescriptiveHomeomorph`. -/
lemma isDescriptiveHomeomorph_def {X Y Q₁ Q₂ : Type*} (ΦX : X → Q₁) (ΦY : Y → Q₂)
    (f : X → Y) :
    IsDescriptiveHomeomorph ΦX ΦY f =
      (descriptive ΦX).IsProximalHomeomorph (descriptive ΦY) f := by rfl

/-- Characterization of `IsDescriptiveHomeomorph`. -/
@[simp, grind =]
lemma isDescriptiveHomeomorph_iff {X Y Q₁ Q₂ : Type*} {ΦX : X → Q₁} {ΦY : Y → Q₂}
    {f : X → Y} :
    IsDescriptiveHomeomorph ΦX ΦY f ↔
      (descriptive ΦX).IsProximalHomeomorph (descriptive ΦY) f := by rfl

/-- An additive group `(G, +)` with probe function `Φ : G → Q` is a **descriptive additive
group** if `(G, descriptive Φ)` is a proximal additive group. -/
def IsDescriptiveAddGroup {G Q : Type*} [AddGroup G] (Φ : G → Q) : Prop :=
  IsProximalAddGroup (descriptive Φ)

/-- Definitional unfolding of `IsDescriptiveAddGroup`. -/
lemma isDescriptiveAddGroup_def {G Q : Type*} [AddGroup G] (Φ : G → Q) :
    IsDescriptiveAddGroup Φ = IsProximalAddGroup (descriptive Φ) := by rfl

/-- Characterization of `IsDescriptiveAddGroup`. -/
@[simp, grind =]
lemma isDescriptiveAddGroup_iff {G Q : Type*} [AddGroup G] {Φ : G → Q} :
    IsDescriptiveAddGroup Φ ↔ IsProximalAddGroup (descriptive Φ) := by rfl

private lemma rel_prod_descriptive_singleton {X Y Q₁ Q₂ : Type*} {Φ₁ : X → Q₁} {Φ₂ : Y → Q₂}
    {a₁ b₁ : X} {a₂ b₂ : Y} (h₁ : Φ₁ a₁ = Φ₁ b₁) (h₂ : Φ₂ a₂ = Φ₂ b₂) :
    ((descriptive Φ₁).prod (descriptive Φ₂)).Rel {(a₁, a₂)} {(b₁, b₂)} := by
  rw [rel_prod_iff]
  intro s t hs ht
  obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp (hs (mem_singleton _))
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (ht (mem_singleton _))
  exact ⟨u, hu, v, hv,
    rel_descriptive_iff.mpr ⟨Φ₁ a₁, ⟨a₁, ⟨(a₁, a₂), hpu, rfl⟩, rfl⟩,
      ⟨b₁, ⟨(b₁, b₂), hpv, rfl⟩, h₁.symm⟩⟩,
    rel_descriptive_iff.mpr ⟨Φ₂ a₂, ⟨a₂, ⟨(a₁, a₂), hpu, rfl⟩, rfl⟩,
      ⟨b₂, ⟨(b₁, b₂), hpv, rfl⟩, h₂.symm⟩⟩⟩

private lemma apply_eq_of_isProximalContinuous_prod {X Y Z Q₁ Q₂ Q₃ : Type*}
    {Φ₁ : X → Q₁} {Φ₂ : Y → Q₂} {Φ₃ : Z → Q₃} {f : X × Y → Z}
    (hf : ((descriptive Φ₁).prod (descriptive Φ₂)).IsProximalContinuous (descriptive Φ₃) f)
    {a₁ b₁ : X} {a₂ b₂ : Y} (h₁ : Φ₁ a₁ = Φ₁ b₁) (h₂ : Φ₂ a₂ = Φ₂ b₂) :
    Φ₃ (f (a₁, a₂)) = Φ₃ (f (b₁, b₂)) := by
  have himg := hf (rel_prod_descriptive_singleton h₁ h₂)
  simpa [eq_comm] using himg

/-- Every descriptive additive group has a probe function with finite range: under the Leader
product proximity on `G × G`, proximal continuity of addition forces `Set.range Φ` to be finite. -/
theorem IsDescriptiveAddGroup.finite_range {G Q : Type*} [AddGroup G] {Φ : G → Q}
    (hG : IsDescriptiveAddGroup Φ) : (Set.range Φ).Finite := by
  by_contra hinf
  have hinf' : (Set.range Φ).Infinite := hinf
  let e : ℕ ↪ Set.range Φ := hinf'.natEmbedding
  let f : ℕ → G := fun n ↦ Classical.choose (e n).2
  have hf : ∀ n, Φ (f n) = (e n).1 := fun n ↦ Classical.choose_spec (e n).2
  have hfinj : Function.Injective (Φ ∘ f) := by
    intro m n hmn
    apply e.injective
    apply Subtype.ext
    exact (hf m).symm.trans (hmn.trans (hf n))
  let A : Set (G × G) := Set.range fun n : ℕ ↦ (f n, -(f n))
  let B : Set (G × G) := {p : G × G | ∃ n m : ℕ, n ≠ m ∧ p = (f n, -(f m))}
  have hAB : ((descriptive Φ).prod (descriptive Φ)).Rel A B := by
    rw [rel_prod_iff]
    intro s t hs ht
    have hexu : ∃ u ∈ s, {n : ℕ | (f n, -(f n)) ∈ u}.Infinite := by
      by_contra hall
      push Not at hall
      have hfin_univ : (Set.univ : Set ℕ).Finite :=
        (s.finite_toSet.biUnion fun u hu ↦ hall u hu).subset fun n _ ↦ by
          obtain ⟨u, hu, hnu⟩ := mem_iUnion₂.mp (hs ⟨n, rfl⟩)
          exact mem_iUnion₂.mpr ⟨u, hu, hnu⟩
      exact Set.infinite_univ hfin_univ
    obtain ⟨u, hu, hu_inf⟩ := hexu
    obtain ⟨n₀, hn₀⟩ := hu_inf.nonempty
    obtain ⟨m₀, hm₀u, hm₀ne⟩ := (hu_inf.sdiff (Set.finite_singleton n₀)).nonempty
    have hne : n₀ ≠ m₀ := fun h ↦ hm₀ne (mem_singleton_iff.mpr h.symm)
    have hBmem : (f n₀, -(f m₀)) ∈ B := ⟨n₀, m₀, hne, rfl⟩
    obtain ⟨v, hv, hmv⟩ := mem_iUnion₂.mp (ht hBmem)
    refine ⟨u, hu, v, hv, ?_, ?_⟩
    · exact (descriptive Φ).rel_of_inter_nonempty
        ⟨f n₀, ⟨(f n₀, -(f n₀)), hn₀, rfl⟩, ⟨(f n₀, -(f m₀)), hmv, rfl⟩⟩
    · exact (descriptive Φ).rel_of_inter_nonempty
        ⟨-(f m₀), ⟨(f m₀, -(f m₀)), hm₀u, rfl⟩, ⟨(f n₀, -(f m₀)), hmv, rfl⟩⟩
  have hadd := (isDescriptiveAddGroup_iff.mp hG).isProximalContinuous_add
  obtain ⟨_, ⟨x, ⟨p, ⟨n, rfl⟩, rfl⟩, hxq⟩, ⟨y, ⟨q, ⟨a, b, hab, rfl⟩, rfl⟩, hyq⟩⟩ :=
    rel_descriptive_iff.mp (hadd hAB)
  have h0 : Φ 0 = Φ (f a + -(f b)) := by
    rw [← add_neg_cancel (f n)]
    exact hxq.trans hyq.symm
  have hstep := apply_eq_of_isProximalContinuous_prod hadd h0 (rfl : Φ (f b) = Φ (f b))
  rw [zero_add, neg_add_cancel_right] at hstep
  exact hab (hfinj hstep).symm

end DescriptiveBasics

/-! ### Descriptive rings (Subsection 3.2, Definition 8) -/

section DescriptiveRingDef

/-- A ring `(R, +, *)` equipped with a descriptive relation `ζ_Φ = descriptive Φ` is a
**descriptive ring** (`PR_{ζ_Φ}`) if `(R, descriptive Φ)` is a proximal ring (i.e., addition,
multiplication, and negation are descriptively continuous). -/
def IsDescriptiveRing {R Q : Type*} [NonUnitalRing R] (Φ : R → Q) : Prop :=
  IsProximalRing (descriptive Φ)

/-- Definitional unfolding of `IsDescriptiveRing`. -/
lemma isDescriptiveRing_def {R Q : Type*} [NonUnitalRing R] (Φ : R → Q) :
    IsDescriptiveRing Φ = IsProximalRing (descriptive Φ) := by rfl

/-- Characterization of `IsDescriptiveRing`. -/
@[simp, grind =]
lemma isDescriptiveRing_iff {R Q : Type*} [NonUnitalRing R] {Φ : R → Q} :
    IsDescriptiveRing Φ ↔ IsProximalRing (descriptive Φ) := by rfl

/-- Every descriptive ring is a proximal ring with respect to `descriptive Φ`. -/
lemma IsDescriptiveRing.toIsProximalRing {R Q : Type*} [NonUnitalRing R] {Φ : R → Q}
    (hR : IsDescriptiveRing Φ) :
    IsProximalRing (descriptive Φ) := hR

/-- Every descriptive ring is a descriptive additive group. -/
lemma IsDescriptiveRing.toIsDescriptiveAddGroup {R Q : Type*} [NonUnitalRing R] {Φ : R → Q}
    (hR : IsDescriptiveRing Φ) :
    IsDescriptiveAddGroup Φ := hR.toIsProximalRing.toIsProximalAddGroup

/-- Every descriptive ring has a probe function with finite range. -/
theorem IsDescriptiveRing.finite_range {R Q : Type*} [NonUnitalRing R] {Φ : R → Q}
    (hR : IsDescriptiveRing Φ) : (Set.range Φ).Finite :=
  hR.toIsDescriptiveAddGroup.finite_range

private lemma exists_pair_of_rel_prod_descriptive_of_finiteRange
    {X Y Q₁ Q₂ : Type*} {Φ₁ : X → Q₁} {Φ₂ : Y → Q₂}
    (hfin₁ : (Set.range Φ₁).Finite) (hfin₂ : (Set.range Φ₂).Finite)
    {A B : Set (X × Y)}
    (hAB : ((descriptive Φ₁).prod (descriptive Φ₂)).Rel A B) :
    ∃ p ∈ A, ∃ q ∈ B, Φ₁ p.1 = Φ₁ q.1 ∧ Φ₂ p.2 = Φ₂ q.2 := by
  classical
  let F₁ : Finset Q₁ := hfin₁.toFinset
  let F₂ : Finset Q₂ := hfin₂.toFinset
  let piece (S : Set (X × Y)) (q : Q₁ × Q₂) : Set (X × Y) :=
    { p ∈ S | Φ₁ p.1 = q.1 ∧ Φ₂ p.2 = q.2 }
  let s : Finset (Set (X × Y)) := (F₁ ×ˢ F₂).image (piece A)
  let t : Finset (Set (X × Y)) := (F₁ ×ˢ F₂).image (piece B)
  have hs : A ⊆ ⋃ u ∈ s, u := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨piece A (Φ₁ p.1, Φ₂ p.2), ?_, hp, rfl, rfl⟩
    refine Finset.mem_image.mpr ⟨(Φ₁ p.1, Φ₂ p.2), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨p.1, rfl⟩,
       (Set.Finite.mem_toFinset _).mpr ⟨p.2, rfl⟩⟩
  have ht : B ⊆ ⋃ v ∈ t, v := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨piece B (Φ₁ p.1, Φ₂ p.2), ?_, hp, rfl, rfl⟩
    refine Finset.mem_image.mpr ⟨(Φ₁ p.1, Φ₂ p.2), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨p.1, rfl⟩,
       (Set.Finite.mem_toFinset _).mpr ⟨p.2, rfl⟩⟩
  obtain ⟨u, hu, v, hv, h1, h2⟩ := rel_prod_iff.mp hAB s t hs ht
  obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨_, ⟨x₁, ⟨p, ⟨hpA, hp1, hp2⟩, hpx⟩, hxq₁⟩, ⟨y₁, ⟨q, ⟨hqB, hq1, hq2⟩, hqy⟩, hyq₁⟩⟩ :=
    rel_descriptive_iff.mp h1
  subst hpx hqy
  refine ⟨p, hpA, q, hqB, ?_, ?_⟩
  · exact hxq₁.trans hyq₁.symm
  · have hq12 : q₁.2 = q₂.2 := by
      obtain ⟨_, ⟨x₂, ⟨p', ⟨_, _, hp'2⟩, hpx'⟩, hxq₂⟩, ⟨y₂, ⟨q', ⟨_, _, hq'2⟩, hqy'⟩, hyq₂⟩⟩ :=
        rel_descriptive_iff.mp h2
      subst hpx' hqy'
      exact hp'2.symm.trans ((hxq₂.trans hyq₂.symm).trans hq'2)
    exact hp2.trans (hq12.trans hq2.symm)

/-- Fiber-congruence criterion for `IsDescriptiveRing`: if `Φ : R → Q` has finite range and the
equivalence relation `Φ a = Φ b` is preserved by `+`, `*`, and `-`, then `(R, Φ)` is a
descriptive ring. -/
theorem isDescriptiveRing_of_congruence_of_finiteRange {R Q : Type*} [NonUnitalRing R]
    {Φ : R → Q} (hfin : (Set.range Φ).Finite)
    (hadd : ∀ a₁ b₁ a₂ b₂ : R, Φ a₁ = Φ b₁ → Φ a₂ = Φ b₂ → Φ (a₁ + a₂) = Φ (b₁ + b₂))
    (hmul : ∀ a₁ b₁ a₂ b₂ : R, Φ a₁ = Φ b₁ → Φ a₂ = Φ b₂ → Φ (a₁ * a₂) = Φ (b₁ * b₂))
    (hneg : ∀ a b : R, Φ a = Φ b → Φ (-a) = Φ (-b)) :
    IsDescriptiveRing Φ := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_, isDescriptiveContinuous_iff_forall.mpr hneg⟩
  · obtain ⟨p, hpA, q, hqB, h1, h2⟩ :=
      exists_pair_of_rel_prod_descriptive_of_finiteRange hfin hfin hAB
    exact rel_descriptive_iff.mpr
      ⟨Φ (p.1 + p.2), ⟨p.1 + p.2, ⟨p, hpA, rfl⟩, rfl⟩,
        ⟨q.1 + q.2, ⟨q, hqB, rfl⟩, (hadd p.1 q.1 p.2 q.2 h1 h2).symm⟩⟩
  · obtain ⟨p, hpA, q, hqB, h1, h2⟩ :=
      exists_pair_of_rel_prod_descriptive_of_finiteRange hfin hfin hAB
    exact rel_descriptive_iff.mpr
      ⟨Φ (p.1 * p.2), ⟨p.1 * p.2, ⟨p, hpA, rfl⟩, rfl⟩,
        ⟨q.1 * q.2, ⟨q, hqB, rfl⟩, (hmul p.1 q.1 p.2 q.2 h1 h2).symm⟩⟩

/-- Complete characterization of descriptive rings: `(R, Φ)` is a descriptive ring iff `Set.range Φ`
is finite and the fiber relation `Φ a = Φ b` is a ring congruence for `+`, `*`, and `-`. -/
theorem isDescriptiveRing_iff_congruence_and_finiteRange {R Q : Type*} [NonUnitalRing R]
    {Φ : R → Q} :
    IsDescriptiveRing Φ ↔
      (Set.range Φ).Finite ∧
      (∀ a₁ b₁ a₂ b₂ : R, Φ a₁ = Φ b₁ → Φ a₂ = Φ b₂ → Φ (a₁ + a₂) = Φ (b₁ + b₂)) ∧
      (∀ a₁ b₁ a₂ b₂ : R, Φ a₁ = Φ b₁ → Φ a₂ = Φ b₂ → Φ (a₁ * a₂) = Φ (b₁ * b₂)) ∧
      (∀ a b : R, Φ a = Φ b → Φ (-a) = Φ (-b)) := by
  refine ⟨fun hR ↦ ⟨hR.finite_range, ?_, ?_, ?_⟩,
    fun ⟨hfin, hadd, hmul, hneg⟩ ↦
      isDescriptiveRing_of_congruence_of_finiteRange hfin hadd hmul hneg⟩
  · intro a₁ b₁ a₂ b₂ h₁ h₂
    exact apply_eq_of_isProximalContinuous_prod hR.toIsProximalRing.isProximalContinuous_add h₁ h₂
  · intro a₁ b₁ a₂ b₂ h₁ h₂
    exact apply_eq_of_isProximalContinuous_prod hR.toIsProximalRing.isProximalContinuous_mul h₁ h₂
  · exact isDescriptiveContinuous_iff_forall.mp hR.toIsProximalRing.isProximalContinuous_neg

/-- Any injective probe function `Φ : R → Q` on a finite ring `R` induces a descriptive ring. -/
theorem isDescriptiveRing_of_injective_of_finite {R Q : Type*} [NonUnitalRing R] [Finite R]
    {Φ : R → Q} (hinj : Function.Injective Φ) :
    IsDescriptiveRing Φ :=
  isDescriptiveRing_of_congruence_of_finiteRange (Set.toFinite _)
    (fun _ _ _ _ h1 h2 ↦ by rw [hinj h1, hinj h2])
    (fun _ _ _ _ h1 h2 ↦ by rw [hinj h1, hinj h2])
    (fun _ _ h ↦ by rw [hinj h])

end DescriptiveRingDef

/-! ### Translations, unit multiplications, closed sets, and products (Lemma 4, Propositions 7–8) -/

section DescriptiveRingProps

/-- Right translation `w ↦ w + a` in a descriptive ring is a descriptive homeomorphism. -/
theorem IsDescriptiveRing.isDescriptiveHomeomorph_addRight {R Q : Type*} [NonUnitalRing R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ) (a : R) :
    IsDescriptiveHomeomorph Φ Φ (fun w ↦ w + a) :=
  hR.toIsProximalRing.isProximalHomeomorph_addRight a

/-- Left translation `w ↦ a + w` in a descriptive ring is a descriptive homeomorphism. -/
theorem IsDescriptiveRing.isDescriptiveHomeomorph_addLeft {R Q : Type*} [NonUnitalRing R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ) (a : R) :
    IsDescriptiveHomeomorph Φ Φ (fun w ↦ a + w) :=
  hR.toIsProximalRing.isProximalHomeomorph_addLeft a

/-- Left multiplication `w ↦ a * w` by an invertible element `a` in a unital descriptive ring is a
descriptive homeomorphism. -/
theorem IsDescriptiveRing.isDescriptiveHomeomorph_mulLeft {R Q : Type*} [Ring R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ) {a : R} (ha : IsUnit a) :
    IsDescriptiveHomeomorph Φ Φ (fun w ↦ a * w) :=
  hR.toIsProximalRing.isProximalHomeomorph_mulLeft ha

/-- Right multiplication `w ↦ w * a` by an invertible element `a` in a unital descriptive ring is a
descriptive homeomorphism. -/
theorem IsDescriptiveRing.isDescriptiveHomeomorph_mulRight {R Q : Type*} [Ring R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ) {a : R} (ha : IsUnit a) :
    IsDescriptiveHomeomorph Φ Φ (fun w ↦ w * a) :=
  hR.toIsProximalRing.isProximalHomeomorph_mulRight ha

/-- If `F` is closed in `(R, τ_{ζ_Φ})`, then `c + F` is closed. -/
theorem IsDescriptiveRing.isClosed_setAdd_singleton_left {R Q : Type*} [NonUnitalRing R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ)
    {F : Set R} (hF : @IsClosed R (descriptive Φ).toTopologicalSpace F) (c : R) :
    @IsClosed R (descriptive Φ).toTopologicalSpace (setAdd {c} F) :=
  IsProximalRing.isClosed_setAdd_singleton_left hR.toIsProximalRing hF c

/-- If `F` is closed in `(R, τ_{ζ_Φ})`, then `c - F` is closed. -/
theorem IsDescriptiveRing.isClosed_setSub_singleton_left {R Q : Type*} [NonUnitalRing R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ)
    {F : Set R} (hF : @IsClosed R (descriptive Φ).toTopologicalSpace F) (c : R) :
    @IsClosed R (descriptive Φ).toTopologicalSpace (setSub {c} F) :=
  IsProximalRing.isClosed_setSub_singleton_left hR.toIsProximalRing hF c

/-- If `F` is closed in `(R, τ_{ζ_Φ})` and `c` is invertible, then `c * F` is closed. -/
theorem IsDescriptiveRing.isClosed_setMul_singleton_left {R Q : Type*} [Ring R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ) {c : R} (hc : IsUnit c)
    {F : Set R} (hF : @IsClosed R (descriptive Φ).toTopologicalSpace F) :
    @IsClosed R (descriptive Φ).toTopologicalSpace (setMul {c} F) :=
  IsProximalRing.isClosed_setMul_singleton_left hR.toIsProximalRing hc hF

/-- If `F` is closed in `(R, τ_{ζ_Φ})` and `c` is invertible, then `F * c` is closed. -/
theorem IsDescriptiveRing.isClosed_setMul_singleton_right {R Q : Type*} [Ring R]
    {Φ : R → Q} (hR : IsDescriptiveRing Φ) {c : R} (hc : IsUnit c)
    {F : Set R} (hF : @IsClosed R (descriptive Φ).toTopologicalSpace F) :
    @IsClosed R (descriptive Φ).toTopologicalSpace (setMul F {c}) :=
  IsProximalRing.isClosed_setMul_singleton_right hR.toIsProximalRing hc hF

/-- The direct product `∀ j, R j` of any indexed family of descriptive rings is a proximal ring
under `CechProximity.pi`. -/
theorem IsDescriptiveRing.pi_cech {J : Type*} {R Q : J → Type*} [∀ j, NonUnitalRing (R j)]
    {Φ : ∀ j, R j → Q j} (h : ∀ j, IsDescriptiveRing (Φ j)) :
    IsProximalRing (CechProximity.pi (fun j ↦ descriptive (Φ j))) :=
  IsProximalRing.pi (fun j ↦ (h j).toIsProximalRing)

private lemma finite_range_pi_probe {J : Type*} [Finite J] {X Q : J → Type*}
    {Φ : ∀ j, X j → Q j} (hfin : ∀ j, (Set.range (Φ j)).Finite) :
    (Set.range (fun (x : ∀ j, X j) (j : J) ↦ Φ j (x j))).Finite := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let S : ∀ j, Finset (Q j) := fun j ↦ (hfin j).toFinset
  refine ((Fintype.piFinset S).finite_toSet).subset ?_
  rintro _ ⟨x, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro j
  exact (Set.Finite.mem_toFinset _).mpr ⟨x j, rfl⟩

/-- The binary direct product `R₁ × R₂` of two descriptive rings with product probe
`Prod.map Φ₁ Φ₂` is a descriptive ring. -/
theorem IsDescriptiveRing.prod {R₁ R₂ Q₁ Q₂ : Type*}
    [NonUnitalRing R₁] [NonUnitalRing R₂] {Φ₁ : R₁ → Q₁} {Φ₂ : R₂ → Q₂}
    (h₁ : IsDescriptiveRing Φ₁) (h₂ : IsDescriptiveRing Φ₂) :
    IsDescriptiveRing (Prod.map Φ₁ Φ₂) := by
  have hfin : (Set.range (Prod.map Φ₁ Φ₂)).Finite := by
    refine (h₁.finite_range.prod h₂.finite_range).subset ?_
    rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
    exact ⟨⟨r₁, rfl⟩, ⟨r₂, rfl⟩⟩
  refine isDescriptiveRing_of_congruence_of_finiteRange hfin ?_ ?_ ?_
  · intro a₁ b₁ a₂ b₂ ha hb
    exact Prod.ext
      (apply_eq_of_isProximalContinuous_prod h₁.toIsProximalRing.isProximalContinuous_add
        (congrArg Prod.fst ha) (congrArg Prod.fst hb))
      (apply_eq_of_isProximalContinuous_prod h₂.toIsProximalRing.isProximalContinuous_add
        (congrArg Prod.snd ha) (congrArg Prod.snd hb))
  · intro a₁ b₁ a₂ b₂ ha hb
    exact Prod.ext
      (apply_eq_of_isProximalContinuous_prod h₁.toIsProximalRing.isProximalContinuous_mul
        (congrArg Prod.fst ha) (congrArg Prod.fst hb))
      (apply_eq_of_isProximalContinuous_prod h₂.toIsProximalRing.isProximalContinuous_mul
        (congrArg Prod.snd ha) (congrArg Prod.snd hb))
  · intro a b hab
    exact Prod.ext
      ((isDescriptiveContinuous_iff_forall.mp h₁.toIsProximalRing.isProximalContinuous_neg)
        a.1 b.1 (congrArg Prod.fst hab))
      ((isDescriptiveContinuous_iff_forall.mp h₂.toIsProximalRing.isProximalContinuous_neg)
        a.2 b.2 (congrArg Prod.snd hab))

/-- The direct product `∀ j : J, R j` of any finite family of descriptive rings is a descriptive
ring under the coordinatewise product probe `fun r j ↦ Φ j (r j)`. -/
theorem IsDescriptiveRing.pi {J : Type*} [Finite J] {R Q : J → Type*}
    [∀ j, NonUnitalRing (R j)] {Φ : ∀ j, R j → Q j}
    (h : ∀ j, IsDescriptiveRing (Φ j)) :
    IsDescriptiveRing (fun (r : ∀ j, R j) (j : J) ↦ Φ j (r j)) := by
  refine isDescriptiveRing_of_congruence_of_finiteRange
    (finite_range_pi_probe fun j ↦ (h j).finite_range) ?_ ?_ ?_
  · intro a₁ b₁ a₂ b₂ ha hb
    ext j
    exact apply_eq_of_isProximalContinuous_prod (h j).toIsProximalRing.isProximalContinuous_add
      (congrFun ha j) (congrFun hb j)
  · intro a₁ b₁ a₂ b₂ ha hb
    ext j
    exact apply_eq_of_isProximalContinuous_prod (h j).toIsProximalRing.isProximalContinuous_mul
      (congrFun ha j) (congrFun hb j)
  · intro a b hab
    ext j
    exact (isDescriptiveContinuous_iff_forall.mp (h j).toIsProximalRing.isProximalContinuous_neg)
      (a j) (b j) (congrFun hab j)

end DescriptiveRingProps

/-! ### Descriptive fields and descriptive modules (Subsection 3.2, Definitions 9–10) -/

section DescriptiveFieldAndModule

/-- A field `(R, +, *)` equipped with a descriptive relation `ζ_Φ = descriptive Φ` is a
**descriptive field** (`PF_{ζ_Φ}`) if `(R, descriptive Φ)` is a proximal field. -/
def IsDescriptiveField {R Q : Type*} [Field R] (Φ : R → Q) : Prop :=
  IsProximalField (descriptive Φ)

/-- Definitional unfolding of `IsDescriptiveField`. -/
lemma isDescriptiveField_def {R Q : Type*} [Field R] (Φ : R → Q) :
    IsDescriptiveField Φ = IsProximalField (descriptive Φ) := by rfl

/-- Characterization of `IsDescriptiveField`. -/
@[simp, grind =]
lemma isDescriptiveField_iff {R Q : Type*} [Field R] {Φ : R → Q} :
    IsDescriptiveField Φ ↔ IsProximalField (descriptive Φ) := by rfl

/-- Every descriptive field is a descriptive ring. -/
lemma IsDescriptiveField.toIsDescriptiveRing {R Q : Type*} [Field R] {Φ : R → Q}
    (hF : IsDescriptiveField Φ) :
    IsDescriptiveRing Φ :=
  (isDescriptiveField_iff.mp hF).toIsProximalRing

/-- Inversion on nonzero elements of a descriptive field is descriptively continuous. -/
lemma IsDescriptiveField.isDescriptiveContinuous_invSubtype {R Q : Type*} [Field R] {Φ : R → Q}
    (hF : IsDescriptiveField Φ) :
    IsDescriptiveContinuous (Φ ∘ (Subtype.val : {x : R // x ≠ 0} → R))
      (Φ ∘ (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R) := by
  rw [isDescriptiveContinuous_def, descriptive_def, ← CechProximity.comap_ofFeature]
  exact (isDescriptiveField_iff.mp hF).isProximalContinuous_invSubtype

/-- Inversion on nonzero elements of a descriptive field is a descriptive homeomorphism. -/
theorem IsDescriptiveField.isDescriptiveHomeomorph_invSubtype {R Q : Type*} [Field R] {Φ : R → Q}
    (hF : IsDescriptiveField Φ) :
    IsDescriptiveHomeomorph (Φ ∘ (Subtype.val : {x : R // x ≠ 0} → R))
      (Φ ∘ (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R) := by
  rw [isDescriptiveHomeomorph_def, descriptive_def, ← CechProximity.comap_ofFeature]
  exact (isDescriptiveField_iff.mp hF).isProximalHomeomorph_invSubtype

/-- Any injective probe function on a finite field induces a descriptive field. -/
theorem isDescriptiveField_of_injective_of_finite {R Q : Type*} [Field R] [Finite R]
    {Φ : R → Q} (hinj : Function.Injective Φ) :
    IsDescriptiveField Φ := by
  refine isDescriptiveField_iff.mpr (isProximalField_iff.mpr
    ⟨isDescriptiveRing_of_injective_of_finite hinj, ?_⟩)
  rw [CechProximity.comap_ofFeature, ← descriptive_def, ← isDescriptiveContinuous_def,
    isDescriptiveContinuous_iff_forall]
  intro w₁ w₂ hw
  have h12 : w₁ = w₂ := Subtype.ext (hinj hw)
  subst h12
  rfl

/-- `ZMod 2` equipped with the identity probe `id : ZMod 2 → ZMod 2` is a non-trivial descriptive
field. -/
theorem isDescriptiveField_zmod_two :
    IsDescriptiveField (id : ZMod 2 → ZMod 2) :=
  isDescriptiveField_of_injective_of_finite Function.injective_id

/-- A left `R`-module `M` with probe `ΦM : M → QM` over a descriptive ring `(R, ΦR)` is a
**descriptive `R`-module** (`PM_{ζ_Φ}`) if `(M, descriptive ΦM)` is a proximal
`(R, descriptive ΦR)`-module. -/
def IsDescriptiveModule {R M QR QM : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ΦR : R → QR) (ΦM : M → QM) : Prop :=
  IsProximalModule (descriptive ΦR) (descriptive ΦM)

/-- Definitional unfolding of `IsDescriptiveModule`. -/
lemma isDescriptiveModule_def {R M QR QM : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (ΦR : R → QR) (ΦM : M → QM) :
    IsDescriptiveModule ΦR ΦM = IsProximalModule (descriptive ΦR) (descriptive ΦM) := by rfl

/-- Characterization of `IsDescriptiveModule`. -/
@[simp, grind =]
lemma isDescriptiveModule_iff {R M QR QM : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {ΦR : R → QR} {ΦM : M → QM} :
    IsDescriptiveModule ΦR ΦM ↔ IsProximalModule (descriptive ΦR) (descriptive ΦM) := by rfl

/-- Every descriptive module is a descriptive additive group. -/
lemma IsDescriptiveModule.toIsDescriptiveAddGroup {R M QR QM : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {ΦR : R → QR} {ΦM : M → QM}
    (hM : IsDescriptiveModule ΦR ΦM) :
    IsDescriptiveAddGroup ΦM :=
  (isDescriptiveModule_iff.mp hM).toIsProximalAddGroup

/-- For any `ε ∈ M` in a descriptive module, `w ↦ w • ε` is descriptively continuous. -/
theorem IsDescriptiveModule.isDescriptiveContinuous_smulRight {R M QR QM : Type*}
    [Ring R] [AddCommGroup M] [Module R M] {ΦR : R → QR} {ΦM : M → QM}
    (hM : IsDescriptiveModule ΦR ΦM) (ε : M) :
    IsDescriptiveContinuous ΦR ΦM (fun w : R ↦ w • ε) :=
  (isDescriptiveModule_iff.mp hM).isProximalContinuous_smulRight ε

/-- For any unit `r ∈ R` in a unital descriptive ring, `e ↦ r • e` is a descriptive
homeomorphism of any descriptive `R`-module. -/
theorem IsDescriptiveModule.isDescriptiveHomeomorph_smulLeft {R M QR QM : Type*}
    [Ring R] [AddCommGroup M] [Module R M] {ΦR : R → QR} {ΦM : M → QM}
    (hM : IsDescriptiveModule ΦR ΦM) {r : R} (hr : IsUnit r) :
    IsDescriptiveHomeomorph ΦM ΦM (fun e : M ↦ r • e) :=
  (isDescriptiveModule_iff.mp hM).isProximalHomeomorph_smulLeft hr

/-- The direct product `∀ j, A j` of any indexed family of descriptive `R`-modules is a
proximal `(R, descriptive ΦR)`-module under `CechProximity.pi`. -/
theorem IsDescriptiveModule.pi_cech {R QR : Type*} [Ring R] {ΦR : R → QR}
    {J : Type*} {A Q : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
    {ΦA : ∀ j, A j → Q j} (h : ∀ j, IsDescriptiveModule ΦR (ΦA j)) :
    IsProximalModule (descriptive ΦR) (CechProximity.pi (fun j ↦ descriptive (ΦA j))) :=
  IsProximalModule.pi (fun j ↦ isDescriptiveModule_iff.mp (h j))

/-- The direct product `∀ j : J, A j` of any finite family of descriptive `R`-modules over a
descriptive ring `(R, ΦR)` is a descriptive `R`-module under the coordinatewise product probe
`fun m j ↦ ΦA j (m j)`. -/
theorem IsDescriptiveModule.pi {R QR : Type*} [Ring R] {ΦR : R → QR}
    {J : Type*} [Finite J] {A Q : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
    {ΦA : ∀ j, A j → Q j} (hR : IsDescriptiveRing ΦR)
    (h : ∀ j, IsDescriptiveModule ΦR (ΦA j)) :
    IsDescriptiveModule ΦR (fun (m : ∀ j, A j) (j : J) ↦ ΦA j (m j)) := by
  let ΦPi : (∀ j, A j) → (∀ j, Q j) := fun m j ↦ ΦA j (m j)
  have hfinPi : (Set.range ΦPi).Finite :=
    finite_range_pi_probe fun j ↦ (h j).toIsDescriptiveAddGroup.finite_range
  refine isDescriptiveModule_iff.mpr (isProximalModule_iff.mpr ⟨?_, ?_, ?_⟩)
  · intro U V hUV
    obtain ⟨p, hpU, q, hqV, h1, h2⟩ :=
      exists_pair_of_rel_prod_descriptive_of_finiteRange hfinPi hfinPi hUV
    have hadd : ΦPi (p.1 + p.2) = ΦPi (q.1 + q.2) := by
      ext j
      exact apply_eq_of_isProximalContinuous_prod
        (isDescriptiveModule_iff.mp (h j)).isProximalContinuous_add
        (congrFun h1 j) (congrFun h2 j)
    exact rel_descriptive_iff.mpr
      ⟨ΦPi (p.1 + p.2), ⟨p.1 + p.2, ⟨p, hpU, rfl⟩, rfl⟩,
        ⟨q.1 + q.2, ⟨q, hqV, rfl⟩, hadd.symm⟩⟩
  · intro U V hUV
    obtain ⟨p, hpU, q, hqV, h1, h2⟩ :=
      exists_pair_of_rel_prod_descriptive_of_finiteRange hR.finite_range hfinPi hUV
    have hsmul : ΦPi (p.1 • p.2) = ΦPi (q.1 • q.2) := by
      ext j
      exact apply_eq_of_isProximalContinuous_prod
        (isDescriptiveModule_iff.mp (h j)).isProximalContinuous_smul
        h1 (congrFun h2 j)
    exact rel_descriptive_iff.mpr
      ⟨ΦPi (p.1 • p.2), ⟨p.1 • p.2, ⟨p, hpU, rfl⟩, rfl⟩,
        ⟨q.1 • q.2, ⟨q, hqV, rfl⟩, hsmul.symm⟩⟩
  · refine isDescriptiveContinuous_iff_forall.mpr fun a b hab ↦ ?_
    ext j
    exact (isDescriptiveContinuous_iff_forall.mp
      (isDescriptiveModule_iff.mp (h j)).isProximalContinuous_neg)
      (a j) (b j) (congrFun hab j)

end DescriptiveFieldAndModule

/-! ### Example 3: Ribbon Complex Boolean Ring `K = {0, rbA, rbB, 1}` (`lines 442–494`) -/

section RibbonComplexExample

/-- The four-element ribbon complex carrier `K = {0, rbA, rbB, 1}`. -/
inductive RibbonComplex : Type
  | zero
  | rbA
  | rbB
  | one
  deriving DecidableEq

namespace RibbonComplex

/-- Explicit enumeration of `RibbonComplex`. -/
def allList : List RibbonComplex := [.zero, .rbA, .rbB, .one]

instance instFintype : Fintype RibbonComplex where
  elems := ⟨↑allList, by decide⟩
  complete x := by cases x <;> decide

/-- Symmetric-difference addition `⊕` on `RibbonComplex`. -/
def add : RibbonComplex → RibbonComplex → RibbonComplex
  | .zero, y => y
  | x, .zero => x
  | .rbA, .rbA => .zero
  | .rbA, .rbB => .one
  | .rbA, .one => .rbB
  | .rbB, .rbA => .one
  | .rbB, .rbB => .zero
  | .rbB, .one => .rbA
  | .one, .rbA => .rbB
  | .one, .rbB => .rbA
  | .one, .one => .zero

/-- Intersection multiplication `⊙` on `RibbonComplex`. -/
def mul : RibbonComplex → RibbonComplex → RibbonComplex
  | .zero, _ => .zero
  | _, .zero => .zero
  | .rbA, .rbA => .rbA
  | .rbA, .rbB => .zero
  | .rbA, .one => .rbA
  | .rbB, .rbA => .zero
  | .rbB, .rbB => .rbB
  | .rbB, .one => .rbB
  | .one, .rbA => .rbA
  | .one, .rbB => .rbB
  | .one, .one => .one

instance instZero : Zero RibbonComplex := ⟨.zero⟩
instance instOne : One RibbonComplex := ⟨.one⟩
instance instAdd : Add RibbonComplex := ⟨add⟩
instance instMul : Mul RibbonComplex := ⟨mul⟩
instance instNeg : Neg RibbonComplex := ⟨id⟩

/-- Commutative Boolean ring structure `(K, ⊕, ⊙)` on `RibbonComplex`. -/
instance instCommRing : CommRing RibbonComplex where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- The ribbon-complex feature probe function `β : RibbonComplex → ℕ`, taking
`β(0) = 0`, `β(rbA) = 4`, `β(rbB) = 5`, and `β(1) = 9`. -/
def beta : RibbonComplex → ℕ
  | .zero => 0
  | .rbA => 4
  | .rbB => 5
  | .one => 9

/-- Evaluation of `β` at `rbA`. -/
@[simp]
lemma beta_rbA : beta .rbA = 4 := by rfl

/-- Evaluation of `β` at `rbB`. -/
@[simp]
lemma beta_rbB : beta .rbB = 5 := by rfl

/-- `β` is injective on `RibbonComplex`. -/
lemma beta_injective : Function.Injective beta := by
  intro a b hab
  cases a <;> cases b <;> simp [beta] at hab <;> rfl

/-- `rbA` and `rbB` are descriptively far under `β`. -/
theorem not_rel_descriptive_rbA_rbB :
    ¬ (descriptive beta).Rel {.rbA} {.rbB} := by
  simp

/-- Any injective feature probe on `RibbonComplex` induces a descriptive ring structure. -/
theorem isDescriptiveRing_of_injective {Q : Type*} {Φ : RibbonComplex → Q}
    (hinj : Function.Injective Φ) : IsDescriptiveRing Φ :=
  isDescriptiveRing_of_injective_of_finite hinj

/-- `(K, ⊕, ⊙, ζ_β)` is a descriptive ring. -/
theorem isDescriptiveRing_beta : IsDescriptiveRing beta :=
  isDescriptiveRing_of_injective beta_injective

/-- `(K, ⊕, ⊙, ζ_β)` is a descriptive module over itself. -/
theorem isDescriptiveModule_beta : IsDescriptiveModule beta beta :=
  isDescriptiveModule_iff.mpr isDescriptiveRing_beta.toIsProximalRing.toIsProximalModule_self

end RibbonComplex

end RibbonComplexExample

end Papers.arxiv_2509_01466
