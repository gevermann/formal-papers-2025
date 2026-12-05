module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "Proximal and Descriptive Topological Rings: Structure and Properties",
arXiv:2509.01466 (arXiv:2509.01466v1), https://arxiv.org/abs/2509.01466v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Topology.Proximity.Cech
public import PaperLib.Topology.Proximity.Group
public import PaperLib.Topology.Proximity.Product
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Proximal Rings and Basic Operations

Formalization of Section 2 (preliminaries on proximal continuity, proximal homeomorphisms, and
proximal groups) and Subsection 3.1 (proximal rings, subset operations, proximal subrings,
translations and dilations, invertibility criteria, preservation of closedness, and finite or
arbitrary direct products) of Maram Almahariq, *Proximal and Descriptive Topological Rings:
Structure and Properties*, `arXiv:2509.01466v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2509_01466.IsProximalAddGroup`: transparent alias for
  `CechProximity.IsAddProximalGroup` (`Definition 2`).
- `Papers.arxiv_2509_01466.IsProximalRing`: proximal ring structure (`Definition 3`).
- `Papers.arxiv_2509_01466.setAdd`, `Papers.arxiv_2509_01466.setMul`,
  `Papers.arxiv_2509_01466.setNeg`, `Papers.arxiv_2509_01466.setSub`: pointwise subset
  operations in a proximal ring (`Definition 4`).
- `Papers.arxiv_2509_01466.not_exists_cechProximity_relSubsetReal`,
  `Papers.arxiv_2509_01466.isProximalRing_indiscrete`,
  `Papers.arxiv_2509_01466.isProximalRing_discrete_of_finite`,
  `Papers.arxiv_2509_01466.isProximalRing_discrete_zmod_two`,
  `Papers.arxiv_2509_01466.not_isProximalRing_discrete_int`: counterexample showing subset
  inclusion on $\mathbb{R}$ (`Example 1`) is not a Čech proximity relation, alongside positive
  subset-inclusion monotonicity, genuine proximal ring instances (indiscrete proximity on any
  ring including $\mathbb{R}$, discrete proximity on any finite ring including the non-indiscrete
  witness `ZMod 2`), and sharpness showing discrete proximity on $\mathbb{Z}$ is not a proximal
  ring.
- `Papers.arxiv_2509_01466.IsProximalRing.subring`,
  `Papers.arxiv_2509_01466.isProximalRing_int_indiscrete`: proximal subring structure
  (`Definition 5`) and $(\mathbb{Z}, +, \cdot)$ inside $\mathbb{R}$.
- `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_addRight`,
  `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_addLeft`: proximal homeomorphism
  of left and right translations (`Lemma 1`).
- `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mulLeft`,
  `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mulRight`,
  `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_mulLeft`,
  `Papers.arxiv_2509_01466.IsProximalRing.isProximalHomeomorph_mulRight`: proximal continuity
  and proximal homeomorphism of left and right multiplications (`Lemma 2`, `Corollary 1`).
- `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulLeft`,
  `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_ne_zero_of_mulLeft`,
  `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulRight`,
  `Papers.arxiv_2509_01466.IsProximalRing.exists_mul_eq_one_ne_zero_of_mulRight`,
  `Papers.arxiv_2509_01466.IsProximalRing.isUnit_of_isProximalHomeomorph_mul`: right, left, and
  two-sided invertibility criteria (`Theorem 1`, `Theorem 2`).
- `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mulLeft_mulRight`,
  `Papers.arxiv_2509_01466.IsProximalRing.isProximalContinuous_mul_swap`: proximal continuity of
  two-sided multiplication and swapped multiplication (`Propositions 1–2`).
- `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setAdd_singleton_left`,
  `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setSub_singleton_left`,
  `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setMul_singleton_left`,
  `Papers.arxiv_2509_01466.IsProximalRing.isClosed_setMul_singleton_right`: preservation of
  closedness under translations, subtractions, and unit multiplications (`Propositions 3–4`,
  `Corollary 2`).
- `Papers.arxiv_2509_01466.IsProximalRing.prod`, `Papers.arxiv_2509_01466.IsProximalRing.pi`:
  direct products of proximal rings (`Proposition 5`, `Corollary 3`).

## Source correspondence

- `main.tex` (`arXiv:2509.01466v1`):
  - Section 2 (`lines 147–171`): `IsProximalAddGroup` (aliasing `CechProximity.IsAddProximalGroup`
    from `PaperLib.Topology.Proximity.Group`, together with `CechProximity.closure`,
    `CechProximity.IsProximalContinuous`, `CechProximity.IsProximalHomeomorph`, and
    `ProximalEquiv` from `PaperLib.Topology.Proximity.Cech`).
  - Subsection 3.1, Definition 3 (`lines 180–192`): `IsProximalRing`.
  - Subsection 3.1, Definition 4 (`lines 194–197`): `setAdd`, `setMul`, `setNeg`, `setSub`.
  - Subsection 3.1, Example 1 (`\label{Ex: real number}`, `lines 200–208`): `relSubsetReal`,
    `not_symm_relSubsetReal`, `not_nonempty_of_relSubsetReal`, `not_union_iff_relSubsetReal`,
    `not_rel_of_inter_nonempty_relSubsetReal`, `not_exists_cechProximity_relSubsetReal`,
    `setAdd_subset_setAdd_of_subset`, `setMul_subset_setMul_of_subset`,
    `setNeg_subset_setNeg_of_subset`, `isProximalRing_indiscrete`, `isProximalRing_indiscrete_real`,
    `isProximalRing_discrete_of_finite`, `isProximalRing_discrete_zmod_two`,
    `not_isProximalRing_discrete_int`.
  - Subsection 3.1, Definition 5 (`lines 210–216`): `IsProximalRing.subring`,
    `isProximalRing_int_indiscrete`.
  - Subsection 3.1, Lemma 1 (`\label{lem:boxplus}`, `lines 217–232`):
    `IsProximalRing.isProximalHomeomorph_addRight`, `IsProximalRing.isProximalHomeomorph_addLeft`.
  - Subsection 3.1, Lemma 2 (`\label{lem:sigma}`, `lines 234–243`):
    `IsProximalRing.isProximalContinuous_mulLeft`, `IsProximalRing.isProximalContinuous_mulRight`.
  - Subsection 3.1, Corollary 1 (`\label{Cor:homo}`, `lines 247–256`):
    `IsProximalRing.isProximalHomeomorph_mulLeft`, `IsProximalRing.isProximalHomeomorph_mulRight`.
  - Subsection 3.1, Theorem 1 (`\label{the:rightinvertible}`, `lines 258–271`):
    `IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulLeft`,
    `IsProximalRing.exists_mul_eq_one_ne_zero_of_mulLeft`.
  - Subsection 3.1, Theorem 2 (`\label{the:leftinvetible}`, `lines 273–279`):
    `IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulRight`,
    `IsProximalRing.exists_mul_eq_one_ne_zero_of_mulRight`,
    `IsProximalRing.isUnit_of_isProximalHomeomorph_mul`.
  - Subsection 3.1, Proposition 1 (`lines 281–288`):
    `IsProximalRing.isProximalContinuous_mulLeft_mulRight`.
  - Subsection 3.1, Proposition 2 (`lines 289–318`): `IsProximalRing.isProximalContinuous_mul_swap`.
  - Subsection 3.1, Proposition 3 (`\label{prop:closed}`, `lines 319–331`):
    `IsProximalRing.isClosed_setAdd_singleton_left`,
    `IsProximalRing.isClosed_setAdd_singleton_right`.
  - Subsection 3.1, Corollary 2 (`lines 332–338`):
    `IsProximalRing.isClosed_setSub_singleton_left`.
  - Subsection 3.1, Proposition 4 (`lines 339–352`):
    `IsProximalRing.isClosed_setMul_singleton_left`,
    `IsProximalRing.isClosed_setMul_singleton_right`.
  - Subsection 3.1, Proposition 5 (`lines 353–365`): `IsProximalRing.prod`.
  - Subsection 3.1, Corollary 3 (`\label{cor:directproduct}`, `lines 366–371`):
    `IsProximalRing.pi`.

## Formalization Notes

- Example 1 (`\label{Ex: real number}`, `lines 200–208`) defines $\mathcal{W}\,\zeta\,\mathcal{K}
  \iff \mathcal{W} \subseteq \mathcal{K}$ on $\mathbb{R}$ as a proximity relation. While $+$,
  $\cdot$, and $-$ preserve subset inclusion, $\subseteq$ is not a Čech proximity relation (it
  violates symmetry, nonemptiness of related sets, right union distributivity, and proximity of
  overlapping sets). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_01466

open Set CechProximity

/-! ### Proximal additive groups (Section 2, Definition 2) -/

section ProximalAddGroup

variable {G : Type*} [AddGroup G]

/-- An additive group `(G, +)` equipped with a Čech proximity `ζ` is a **proximal additive group**
if addition `G × G → G` (with respect to the Leader product proximity `ζ.prod ζ`) and negation
`G → G` are proximally continuous. This is a transparent alias for
`CechProximity.IsAddProximalGroup`. -/
abbrev IsProximalAddGroup (ζ : CechProximity G) : Prop :=
  CechProximity.IsAddProximalGroup ζ

/-- Definitional unfolding of `IsProximalAddGroup`. -/
lemma isProximalAddGroup_def (ζ : CechProximity G) :
    IsProximalAddGroup ζ =
      ((ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 + p.2) ∧
        ζ.IsProximalContinuous ζ Neg.neg) :=
  CechProximity.isAddProximalGroup_def ζ

/-- Characterization of `IsProximalAddGroup`. -/
lemma isProximalAddGroup_iff {ζ : CechProximity G} :
    IsProximalAddGroup ζ ↔
      (ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 + p.2) ∧
        ζ.IsProximalContinuous ζ Neg.neg :=
  CechProximity.isAddProximalGroup_iff

/-- Addition in a proximal additive group is proximally continuous. -/
lemma IsProximalAddGroup.isProximalContinuous_add {ζ : CechProximity G}
    (hG : IsProximalAddGroup ζ) :
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 + p.2) :=
  CechProximity.IsAddProximalGroup.isProximalContinuous_add hG

/-- Negation in a proximal additive group is proximally continuous. -/
lemma IsProximalAddGroup.isProximalContinuous_neg {ζ : CechProximity G}
    (hG : IsProximalAddGroup ζ) :
    ζ.IsProximalContinuous ζ Neg.neg :=
  CechProximity.IsAddProximalGroup.isProximalContinuous_neg hG

/-- Subtraction `(x, y) ↦ x - y` in a proximal additive group is proximally continuous. -/
lemma IsProximalAddGroup.isProximalContinuous_sub {ζ : CechProximity G}
    (hG : IsProximalAddGroup ζ) :
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : G × G ↦ p.1 - p.2) := by
  have hmap : (fun p : G × G ↦ p.1 - p.2) =
      (fun p : G × G ↦ p.1 + p.2) ∘ Prod.map id Neg.neg := by
    ext p
    simp [sub_eq_add_neg]
  rw [hmap]
  exact hG.isProximalContinuous_add.comp
    ((isProximalContinuous_id ζ).prodMap hG.isProximalContinuous_neg)

/-- Negation `x ↦ -x` is a proximal homeomorphism of any proximal additive group. -/
lemma IsProximalAddGroup.isProximalHomeomorph_neg {ζ : CechProximity G}
    (hG : IsProximalAddGroup ζ) :
    ζ.IsProximalHomeomorph ζ Neg.neg :=
  (CechProximity.IsAddProximalGroup.proximalEquivNeg hG).isProximalHomeomorph

/-- Right translation `w ↦ w + c` is a proximal homeomorphism of a proximal additive group. -/
lemma IsProximalAddGroup.isProximalHomeomorph_addRight {ζ : CechProximity G}
    (hG : IsProximalAddGroup ζ) (c : G) :
    ζ.IsProximalHomeomorph ζ (fun w ↦ w + c) :=
  (CechProximity.IsAddProximalGroup.proximalEquivAddRight hG c).isProximalHomeomorph

/-- Left translation `w ↦ c + w` is a proximal homeomorphism of a proximal additive group. -/
lemma IsProximalAddGroup.isProximalHomeomorph_addLeft {ζ : CechProximity G}
    (hG : IsProximalAddGroup ζ) (c : G) :
    ζ.IsProximalHomeomorph ζ (fun w ↦ c + w) :=
  (CechProximity.IsAddProximalGroup.proximalEquivAddLeft hG c).isProximalHomeomorph

end ProximalAddGroup

/-! ### Proximal rings and subset operations (Subsection 3.1, Definitions 3–4) -/

section ProximalRingDef

variable {R : Type*} [NonUnitalRing R]

/-- A ring `(R, +, *)` equipped with a Čech proximity `ζ` is a **proximal ring** if addition,
multiplication, and negation are proximally continuous with respect to `ζ` and `ζ.prod ζ`. -/
@[expose]
def IsProximalRing (ζ : CechProximity R) : Prop :=
  (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 + p.2) ∧
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 * p.2) ∧
    ζ.IsProximalContinuous ζ Neg.neg

/-- Definitional unfolding of `IsProximalRing`. -/
lemma isProximalRing_def (ζ : CechProximity R) :
    IsProximalRing ζ =
      ((ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 + p.2) ∧
        (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 * p.2) ∧
        ζ.IsProximalContinuous ζ Neg.neg) := rfl

/-- Characterization of `IsProximalRing`. -/
@[simp, grind =]
lemma isProximalRing_iff {ζ : CechProximity R} :
    IsProximalRing ζ ↔
      (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 + p.2) ∧
        (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 * p.2) ∧
        ζ.IsProximalContinuous ζ Neg.neg := Iff.rfl

/-- Every proximal ring is a proximal additive group. -/
lemma IsProximalRing.toIsProximalAddGroup {ζ : CechProximity R} (hR : IsProximalRing ζ) :
    IsProximalAddGroup ζ := ⟨hR.1, hR.2.2⟩

/-- Addition in a proximal ring is proximally continuous. -/
lemma IsProximalRing.isProximalContinuous_add {ζ : CechProximity R} (hR : IsProximalRing ζ) :
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 + p.2) := hR.1

/-- Multiplication in a proximal ring is proximally continuous. -/
lemma IsProximalRing.isProximalContinuous_mul {ζ : CechProximity R} (hR : IsProximalRing ζ) :
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 * p.2) := hR.2.1

/-- Negation in a proximal ring is proximally continuous. -/
lemma IsProximalRing.isProximalContinuous_neg {ζ : CechProximity R} (hR : IsProximalRing ζ) :
    ζ.IsProximalContinuous ζ Neg.neg := hR.2.2

/-- Subtraction in a proximal ring is proximally continuous. -/
lemma IsProximalRing.isProximalContinuous_sub {ζ : CechProximity R} (hR : IsProximalRing ζ) :
    (ζ.prod ζ).IsProximalContinuous ζ (fun p : R × R ↦ p.1 - p.2) :=
  hR.toIsProximalAddGroup.isProximalContinuous_sub

end ProximalRingDef

section SetOps

/-- Pointwise sum `W + K = {w + k | w ∈ W, k ∈ K}` of two subsets of an additive magma. -/
def setAdd {R : Type*} [Add R] (W K : Set R) : Set R := Set.image2 (· + ·) W K

/-- Pointwise product `W * K = {w * k | w ∈ W, k ∈ K}` of two subsets of a magma. -/
def setMul {R : Type*} [Mul R] (W K : Set R) : Set R := Set.image2 (· * ·) W K

/-- Pointwise negation `-W = {-w | w ∈ W}` of a subset. -/
def setNeg {R : Type*} [Neg R] (W : Set R) : Set R := Neg.neg '' W

/-- Pointwise difference `W - K = {w - k | w ∈ W, k ∈ K}` of two subsets. -/
def setSub {R : Type*} [Sub R] (W K : Set R) : Set R := Set.image2 (· - ·) W K

/-- Definitional unfolding of `setAdd`. -/
lemma setAdd_def {R : Type*} [Add R] (W K : Set R) :
    setAdd W K = Set.image2 (· + ·) W K := by
  unfold setAdd
  rfl

/-- Definitional unfolding of `setMul`. -/
lemma setMul_def {R : Type*} [Mul R] (W K : Set R) :
    setMul W K = Set.image2 (· * ·) W K := by
  unfold setMul
  rfl

/-- Definitional unfolding of `setNeg`. -/
lemma setNeg_def {R : Type*} [Neg R] (W : Set R) :
    setNeg W = Neg.neg '' W := by
  unfold setNeg
  rfl

/-- Definitional unfolding of `setSub`. -/
lemma setSub_def {R : Type*} [Sub R] (W K : Set R) :
    setSub W K = Set.image2 (· - ·) W K := by
  unfold setSub
  rfl

/-- Membership characterization for `setAdd`. -/
@[simp]
lemma mem_setAdd_iff {R : Type*} [Add R] {W K : Set R} {x : R} :
    x ∈ setAdd W K ↔ ∃ w ∈ W, ∃ k ∈ K, w + k = x := Iff.rfl

/-- Membership characterization for `setMul`. -/
@[simp]
lemma mem_setMul_iff {R : Type*} [Mul R] {W K : Set R} {x : R} :
    x ∈ setMul W K ↔ ∃ w ∈ W, ∃ k ∈ K, w * k = x := Iff.rfl

/-- Membership characterization for `setNeg`. -/
@[simp]
lemma mem_setNeg_iff {R : Type*} [Neg R] {W : Set R} {x : R} :
    x ∈ setNeg W ↔ ∃ w ∈ W, -w = x := Iff.rfl

/-- Membership characterization for `setSub`. -/
@[simp]
lemma mem_setSub_iff {R : Type*} [Sub R] {W K : Set R} {x : R} :
    x ∈ setSub W K ↔ ∃ w ∈ W, ∃ k ∈ K, w - k = x := Iff.rfl

/-- Left singleton translation equals image under `(c + ·)`. -/
lemma setAdd_singleton_left {R : Type*} [Add R] (c : R) (F : Set R) :
    setAdd {c} F = (fun w ↦ c + w) '' F := by
  ext x
  simp

/-- Right singleton translation equals image under `(· + c)`. -/
lemma setAdd_singleton_right {R : Type*} [Add R] (F : Set R) (c : R) :
    setAdd F {c} = (fun w ↦ w + c) '' F := by
  ext x
  simp

/-- Left singleton subtraction equals image under `(c - ·)`. -/
lemma setSub_singleton_left {R : Type*} [Sub R] (c : R) (F : Set R) :
    setSub {c} F = (fun w ↦ c - w) '' F := by
  ext x
  simp

/-- Left singleton multiplication equals image under `(c * ·)`. -/
lemma setMul_singleton_left {R : Type*} [Mul R] (c : R) (V : Set R) :
    setMul {c} V = (fun w ↦ c * w) '' V := by
  ext x
  simp

/-- Right singleton multiplication equals image under `(· * c)`. -/
lemma setMul_singleton_right {R : Type*} [Mul R] (V : Set R) (c : R) :
    setMul V {c} = (fun w ↦ w * c) '' V := by
  ext x
  simp

end SetOps

/-! ### Example 1 on `ℝ` and canonical proximal rings (Subsection 3.1, Example 1) -/

section ExampleOne

/-- The subset-inclusion relation `W ⊆ K` on `Set ℝ` considered in Example 1 of
`arXiv:2509.01466v1`. -/
def relSubsetReal (W K : Set ℝ) : Prop := W ⊆ K

/-- Subset inclusion on `Set ℝ` fails symmetry: `{0} ⊆ {0, 1}` while `{0, 1} ⊈ {0}`. -/
theorem not_symm_relSubsetReal :
    ¬ ∀ W K : Set ℝ, relSubsetReal W K → relSubsetReal K W := by
  intro h
  have hsub : relSubsetReal ({0} : Set ℝ) ({0, 1} : Set ℝ) := by simp [relSubsetReal]
  have hrev := h {0} {0, 1} hsub
  have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := hrev (by simp)
  norm_num at h1

/-- Subset inclusion on `Set ℝ` fails the nonemptiness axiom: `∅ ⊆ {0}`. -/
theorem not_nonempty_of_relSubsetReal :
    ¬ ∀ W K : Set ℝ, relSubsetReal W K → W.Nonempty ∧ K.Nonempty := by
  intro h
  have hempty : (∅ : Set ℝ).Nonempty := (h ∅ {0} (empty_subset _)).1
  simp at hempty

/-- Subset inclusion on `Set ℝ` fails right union distributivity: `{0, 1} ⊆ {0} ∪ {1}`. -/
theorem not_union_iff_relSubsetReal :
    ¬ ∀ W K₁ K₂ : Set ℝ,
      relSubsetReal W (K₁ ∪ K₂) ↔ relSubsetReal W K₁ ∨ relSubsetReal W K₂ := by
  intro h
  have hunion : relSubsetReal ({0, 1} : Set ℝ) (({0} : Set ℝ) ∪ ({1} : Set ℝ)) := by
    intro x hx
    exact hx
  rcases (h {0, 1} {0} {1}).mp hunion with h0 | h1
  · have : (1 : ℝ) ∈ ({0} : Set ℝ) := h0 (by simp)
    norm_num at this
  · have : (0 : ℝ) ∈ ({1} : Set ℝ) := h1 (by simp)
    norm_num at this

/-- Subset inclusion on `Set ℝ` fails proximity of overlapping sets: `{0, 1} ∩ {1, 2}` is nonempty,
yet `{0, 1} ⊈ {1, 2}`. -/
theorem not_rel_of_inter_nonempty_relSubsetReal :
    ¬ ∀ W K : Set ℝ, (W ∩ K).Nonempty → relSubsetReal W K := by
  intro h
  have hinter : (({0, 1} : Set ℝ) ∩ ({1, 2} : Set ℝ)).Nonempty := ⟨1, by simp⟩
  have h0 : (0 : ℝ) ∈ ({1, 2} : Set ℝ) := h {0, 1} {1, 2} hinter (by simp)
  norm_num at h0

/-- No `CechProximity ℝ` has relation `W ⊆ K`. -/
theorem not_exists_cechProximity_relSubsetReal :
    ¬ ∃ ζ : CechProximity ℝ, ∀ W K : Set ℝ, ζ.Rel W K ↔ relSubsetReal W K := by
  rintro ⟨ζ, hζ⟩
  apply not_nonempty_of_relSubsetReal
  intro W K hWK
  exact ζ.nonempty_of_rel ((hζ W K).mpr hWK)

/-- Pointwise addition preserves subset inclusion on `ℝ`. -/
lemma setAdd_subset_setAdd_of_subset {W₁ W₂ K₁ K₂ : Set ℝ}
    (hW : W₁ ⊆ W₂) (hK : K₁ ⊆ K₂) : setAdd W₁ K₁ ⊆ setAdd W₂ K₂ :=
  Set.image2_subset hW hK

/-- Pointwise multiplication preserves subset inclusion on `ℝ`. -/
lemma setMul_subset_setMul_of_subset {W₁ W₂ K₁ K₂ : Set ℝ}
    (hW : W₁ ⊆ W₂) (hK : K₁ ⊆ K₂) : setMul W₁ K₁ ⊆ setMul W₂ K₂ :=
  Set.image2_subset hW hK

/-- Pointwise negation preserves subset inclusion on `ℝ`. -/
lemma setNeg_subset_setNeg_of_subset {W K : Set ℝ} (hWK : W ⊆ K) :
    setNeg W ⊆ setNeg K :=
  Set.image_mono hWK

/-- Every ring equipped with the indiscrete Čech proximity `CechProximity.indiscrete R` is a
proximal ring. -/
theorem isProximalRing_indiscrete (R : Type*) [NonUnitalRing R] :
    IsProximalRing (indiscrete R) := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ((indiscrete R).prod (indiscrete R)).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨a.1 + a.2, a, ha, rfl⟩, ⟨b.1 + b.2, b, hb, rfl⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ((indiscrete R).prod (indiscrete R)).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨a.1 * a.2, a, ha, rfl⟩, ⟨b.1 * b.2, b, hb, rfl⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (indiscrete R).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨-a, a, ha, rfl⟩, ⟨-b, b, hb, rfl⟩⟩

/-- `(ℝ, +, ·)` equipped with the indiscrete Čech proximity is a proximal ring. -/
theorem isProximalRing_indiscrete_real : IsProximalRing (indiscrete ℝ) :=
  isProximalRing_indiscrete ℝ

private lemma rel_prod_discrete_of_finite {X Y : Type*} [Finite X] [Finite Y]
    {A B : Set (X × Y)} (hAB : ((discrete X).prod (discrete Y)).Rel A B) :
    (A ∩ B).Nonempty := by
  classical
  let s : Finset (Set (X × Y)) := A.toFinite.toFinset.image fun p ↦ ({p} : Set (X × Y))
  let t : Finset (Set (X × Y)) := B.toFinite.toFinset.image fun p ↦ ({p} : Set (X × Y))
  have hs : A ⊆ ⋃ u ∈ s, u := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨{p}, ?_, mem_singleton p⟩
    exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩
  have ht : B ⊆ ⋃ v ∈ t, v := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨{p}, ?_, mem_singleton p⟩
    exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩
  obtain ⟨u, hu, v, hv, h1, h2⟩ := rel_prod_iff.mp hAB s t hs ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x₁, hx₁p, hx₁q⟩ := rel_discrete_iff.mp h1
  obtain ⟨y₁, hy₁p, hy₁q⟩ := rel_discrete_iff.mp h2
  simp only [image_singleton, mem_singleton_iff] at hx₁p hx₁q hy₁p hy₁q
  have hpq : p = q := Prod.ext (hx₁p.symm.trans hx₁q) (hy₁p.symm.trans hy₁q)
  subst hpq
  exact ⟨p, (Set.Finite.mem_toFinset _).mp hp, (Set.Finite.mem_toFinset _).mp hq⟩

/-- Every finite ring equipped with the discrete Čech proximity `CechProximity.discrete R` is a
proximal ring. -/
theorem isProximalRing_discrete_of_finite (R : Type*) [NonUnitalRing R] [Finite R] :
    IsProximalRing (discrete R) := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · obtain ⟨p, hpA, hpB⟩ := rel_prod_discrete_of_finite hAB
    exact rel_discrete_iff.mpr ⟨p.1 + p.2, ⟨p, hpA, rfl⟩, ⟨p, hpB, rfl⟩⟩
  · obtain ⟨p, hpA, hpB⟩ := rel_prod_discrete_of_finite hAB
    exact rel_discrete_iff.mpr ⟨p.1 * p.2, ⟨p, hpA, rfl⟩, ⟨p, hpB, rfl⟩⟩
  · obtain ⟨a, ha, hb⟩ := rel_discrete_iff.mp hAB
    exact rel_discrete_iff.mpr ⟨-a, ⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

/-- Explicit non-vacuity witness: `ZMod 2` equipped with the discrete Čech proximity is a
nontrivial proximal ring whose proximity is strictly finer than the indiscrete proximity. -/
theorem isProximalRing_discrete_zmod_two :
    IsProximalRing (discrete (ZMod 2)) ∧ discrete (ZMod 2) ≠ indiscrete (ZMod 2) := by
  refine ⟨isProximalRing_discrete_of_finite (ZMod 2), fun h ↦ ?_⟩
  have hrel : (discrete (ZMod 2)).Rel ({0} : Set (ZMod 2)) {1} := by
    rw [h]
    exact rel_indiscrete_iff.mpr ⟨singleton_nonempty 0, singleton_nonempty 1⟩
  obtain ⟨x, hx0, hx1⟩ := rel_discrete_iff.mp hrel
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  exact h01 ((mem_singleton_iff.mp hx0).symm.trans (mem_singleton_iff.mp hx1))

/-- Sharpness of `isProximalRing_discrete_of_finite`: the infinite ring `(ℤ, +, ·)` equipped
with the discrete Čech proximity is not a proximal ring, since `(ℤ, +, discrete ℤ)` fails to
be an additive proximal group (`CechProximity.not_isAddProximalGroup_discrete_int`). -/
theorem not_isProximalRing_discrete_int : ¬ IsProximalRing (discrete ℤ) :=
  fun h ↦ CechProximity.not_isAddProximalGroup_discrete_int h.toIsProximalAddGroup

end ExampleOne

/-! ### Proximal subrings (Subsection 3.1, Definition 5) -/

section Subrings

/-- Any subring `S` of a proximal ring `(R, ζ)` (or any non-unital ring hom `f : S →ₙ+* R`)
inherits a proximal ring structure via `ζ.comap f`. -/
theorem IsProximalRing.subtype {R : Type*} [NonUnitalRing R] {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {S : Type*} [NonUnitalRing S] (f : S →ₙ+* R) :
    IsProximalRing (ζ.comap f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isProximalContinuous_comap_iff]
    have hcomp : ((f : S → R) ∘ fun p : S × S ↦ p.1 + p.2) =
        (fun p : R × R ↦ p.1 + p.2) ∘ Prod.map f f := by
      ext p
      simp
    rw [hcomp]
    exact hR.isProximalContinuous_add.comp
      ((isProximalContinuous_comap f ζ).prodMap (isProximalContinuous_comap f ζ))
  · rw [isProximalContinuous_comap_iff]
    have hcomp : ((f : S → R) ∘ fun p : S × S ↦ p.1 * p.2) =
        (fun p : R × R ↦ p.1 * p.2) ∘ Prod.map f f := by
      ext p
      simp
    rw [hcomp]
    exact hR.isProximalContinuous_mul.comp
      ((isProximalContinuous_comap f ζ).prodMap (isProximalContinuous_comap f ζ))
  · rw [isProximalContinuous_comap_iff]
    have hcomp : ((f : S → R) ∘ Neg.neg) = Neg.neg ∘ f := by
      ext x
      simp
    rw [hcomp]
    exact hR.isProximalContinuous_neg.comp (isProximalContinuous_comap f ζ)

/-- Every subring `S : Subring R` of a proximal ring `(R, ζ)` is a proximal ring under the
subspace proximity `ζ.comap Subtype.val`. -/
theorem IsProximalRing.subring {R : Type*} [Ring R] {ζ : CechProximity R}
    (hR : IsProximalRing ζ) (S : Subring R) :
    IsProximalRing (ζ.comap (Subtype.val : S → R)) :=
  hR.subtype S.subtype.toNonUnitalRingHom

/-- `(ℤ, +, ·)` is a proximal subring of `(ℝ, +, ·, indiscrete ℝ)` via `Int.cast`. -/
theorem isProximalRing_int_indiscrete :
    IsProximalRing ((indiscrete ℝ).comap (Int.cast : ℤ → ℝ)) :=
  isProximalRing_indiscrete_real.subtype (Int.castRingHom ℝ).toNonUnitalRingHom

end Subrings

/-! ### Translations, multiplications, invertibility, and closed sets (Lemmas 1–2, Corollaries 1–2,
Theorems 1–2, Propositions 1–4) -/

section TranslationsAndUnits

variable {R : Type*} [NonUnitalRing R]

/-- **Lemma 1(1)**: right translation `w ↦ w + c` in a proximal ring is a
proximal homeomorphism. -/
theorem IsProximalRing.isProximalHomeomorph_addRight {ζ : CechProximity R}
    (hR : IsProximalRing ζ) (c : R) :
    ζ.IsProximalHomeomorph ζ (fun w ↦ w + c) :=
  hR.toIsProximalAddGroup.isProximalHomeomorph_addRight c

/-- **Lemma 1(2)**: left translation `w ↦ c + w` in a proximal ring is a
proximal homeomorphism. -/
theorem IsProximalRing.isProximalHomeomorph_addLeft {ζ : CechProximity R}
    (hR : IsProximalRing ζ) (c : R) :
    ζ.IsProximalHomeomorph ζ (fun w ↦ c + w) :=
  hR.toIsProximalAddGroup.isProximalHomeomorph_addLeft c

/-- **Lemma 2(1)**: left multiplication `w ↦ a * w` in a proximal ring is
proximally continuous. -/
theorem IsProximalRing.isProximalContinuous_mulLeft {ζ : CechProximity R}
    (hR : IsProximalRing ζ) (a : R) :
    ζ.IsProximalContinuous ζ (fun w ↦ a * w) :=
  hR.isProximalContinuous_mul.comp
    ((isProximalContinuous_const ζ ζ a).prodMk (isProximalContinuous_id ζ))

/-- **Lemma 2(2)**: right multiplication `w ↦ w * a` in a proximal ring is
proximally continuous. -/
theorem IsProximalRing.isProximalContinuous_mulRight {ζ : CechProximity R}
    (hR : IsProximalRing ζ) (a : R) :
    ζ.IsProximalContinuous ζ (fun w ↦ w * a) :=
  hR.isProximalContinuous_mul.comp
    ((isProximalContinuous_id ζ).prodMk (isProximalContinuous_const ζ ζ a))

/-- **Proposition 1**: the two-sided multiplication map `r ↦ w * r * k` in a proximal ring is
proximally continuous. -/
theorem IsProximalRing.isProximalContinuous_mulLeft_mulRight {ζ : CechProximity R}
    (hR : IsProximalRing ζ) (w k : R) :
    ζ.IsProximalContinuous ζ (fun r ↦ w * r * k) :=
  (hR.isProximalContinuous_mulRight k).comp (hR.isProximalContinuous_mulLeft w)

/-- **Proposition 2**: the swapped multiplication map `(w₀, w₁) ↦ w₁ * w₀` on `R × R` is
proximally continuous. -/
theorem IsProximalRing.isProximalContinuous_mul_swap {θ : CechProximity R}
    (hR : IsProximalRing θ) :
    (θ.prod θ).IsProximalContinuous θ (fun p : R × R ↦ p.2 * p.1) :=
  hR.isProximalContinuous_mul.comp (isProximalContinuous_swap θ θ)

/-- **Proposition 3**: if `F` is closed in `(R, τ_ζ)`, then `ε + F` is
closed for every `ε ∈ R`. -/
theorem IsProximalRing.isClosed_setAdd_singleton_left {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {F : Set R} (hF : @IsClosed R ζ.toTopologicalSpace F) (ε : R) :
    @IsClosed R ζ.toTopologicalSpace (setAdd {ε} F) := by
  rw [setAdd_singleton_left]
  exact ((hR.isProximalHomeomorph_addLeft ε).isClosed_image).mpr hF

/-- Right-translated closed sets `F + ε` are closed in `(R, τ_ζ)`. -/
theorem IsProximalRing.isClosed_setAdd_singleton_right {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {F : Set R} (hF : @IsClosed R ζ.toTopologicalSpace F) (ε : R) :
    @IsClosed R ζ.toTopologicalSpace (setAdd F {ε}) := by
  rw [setAdd_singleton_right]
  exact ((hR.isProximalHomeomorph_addRight ε).isClosed_image).mpr hF

/-- **Corollary 2**: if `F` is closed in `(R, τ_ζ)`, then `ε - F = {ε - f | f ∈ F}` is closed for
every `ε ∈ R`. -/
theorem IsProximalRing.isClosed_setSub_singleton_left {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {F : Set R} (hF : @IsClosed R ζ.toTopologicalSpace F) (ε : R) :
    @IsClosed R ζ.toTopologicalSpace (setSub {ε} F) := by
  have hsub : setSub {ε} F = setAdd {ε} (setNeg F) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, setNeg_def]
  exact hR.isClosed_setAdd_singleton_left
    ((hR.toIsProximalAddGroup.isProximalHomeomorph_neg.isClosed_image).mpr hF) ε

end TranslationsAndUnits

section UnitalResults

variable {R : Type*} [Ring R]

/-- **Corollary 1(1)**: in a unital proximal ring, left multiplication by an
invertible element `a` is a proximal homeomorphism. -/
theorem IsProximalRing.isProximalHomeomorph_mulLeft {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {a : R} (ha : IsUnit a) :
    ζ.IsProximalHomeomorph ζ (fun w ↦ a * w) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨hR.isProximalContinuous_mulLeft (u : R), fun w ↦ (↑u⁻¹ : R) * w,
    fun w ↦ u.inv_mul_cancel_left w, fun w ↦ u.mul_inv_cancel_left w,
    hR.isProximalContinuous_mulLeft (↑u⁻¹ : R)⟩

/-- **Corollary 1(2)**: in a unital proximal ring, right multiplication by an
invertible element `a` is a proximal homeomorphism. -/
theorem IsProximalRing.isProximalHomeomorph_mulRight {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {a : R} (ha : IsUnit a) :
    ζ.IsProximalHomeomorph ζ (fun w ↦ w * a) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨hR.isProximalContinuous_mulRight (u : R), fun w ↦ w * (↑u⁻¹ : R),
    fun w ↦ u.mul_inv_cancel_right w, fun w ↦ u.inv_mul_cancel_right w,
    hR.isProximalContinuous_mulRight (↑u⁻¹ : R)⟩

/-- **Theorem 1**: in a unital ring with Čech proximity `θ`, if
left multiplication `w ↦ ε * w` is a proximal homeomorphism, then `ε` is right invertible
(generalizing the paper's statement by dropping the redundant hypotheses `IsProximalRing θ` and
`ε ≠ 0`). -/
theorem IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulLeft {θ : CechProximity R}
    {ε : R} (h : θ.IsProximalHomeomorph θ (fun w ↦ ε * w)) :
    ∃ b : R, ε * b = 1 := by
  obtain ⟨_, g, _, hright, _⟩ := isProximalHomeomorph_iff.mp h
  exact ⟨g 1, hright 1⟩

/-- **Theorem 1 (nonzero right inverse)**: in a nontrivial unital ring with Čech proximity `θ`,
if left multiplication `w ↦ ε * w` is a proximal homeomorphism, then `ε` admits a nonzero
right inverse (capturing the step `ρ̂_ε(1) ≠ 0` in the proof of Theorem 1). -/
theorem IsProximalRing.exists_mul_eq_one_ne_zero_of_mulLeft
    [Nontrivial R] {θ : CechProximity R} {ε : R}
    (h : θ.IsProximalHomeomorph θ (fun w ↦ ε * w)) :
    ∃ b : R, b ≠ 0 ∧ ε * b = 1 := by
  obtain ⟨b, hb⟩ := IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulLeft h
  refine ⟨b, fun hb0 ↦ ?_, hb⟩
  rw [hb0, mul_zero] at hb
  exact zero_ne_one hb

/-- **Theorem 2**: in a unital ring with Čech proximity `θ`, if
right multiplication `k ↦ k * lam` is a proximal homeomorphism, then `lam` is left invertible
(generalizing the paper's statement by dropping the redundant hypotheses `IsProximalRing θ` and
`lam ≠ 0`). -/
theorem IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulRight {θ : CechProximity R}
    {lam : R} (h : θ.IsProximalHomeomorph θ (fun k ↦ k * lam)) :
    ∃ b : R, b * lam = 1 := by
  obtain ⟨_, g, _, hright, _⟩ := isProximalHomeomorph_iff.mp h
  exact ⟨g 1, hright 1⟩

/-- **Theorem 2 (nonzero left inverse)**: in a nontrivial unital ring with Čech proximity `θ`,
if right multiplication `k ↦ k * lam` is a proximal homeomorphism, then `lam` admits a nonzero
left inverse. -/
theorem IsProximalRing.exists_mul_eq_one_ne_zero_of_mulRight
    [Nontrivial R] {θ : CechProximity R} {lam : R}
    (h : θ.IsProximalHomeomorph θ (fun k ↦ k * lam)) :
    ∃ b : R, b ≠ 0 ∧ b * lam = 1 := by
  obtain ⟨b, hb⟩ := IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulRight h
  refine ⟨b, fun hb0 ↦ ?_, hb⟩
  rw [hb0, zero_mul] at hb
  exact zero_ne_one hb

/-- Two-sided invertibility consequence of Theorems 1 and 2 (`line 279`): if both left and right
multiplication by `η` are proximal homeomorphisms, then `η` is a unit. -/
theorem IsProximalRing.isUnit_of_isProximalHomeomorph_mul {θ : CechProximity R}
    {η : R} (hleft : θ.IsProximalHomeomorph θ (fun w ↦ η * w))
    (hright : θ.IsProximalHomeomorph θ (fun k ↦ k * η)) :
    IsUnit η := by
  obtain ⟨b, hb⟩ := IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulLeft hleft
  obtain ⟨c, hc⟩ := IsProximalRing.exists_mul_eq_one_of_isProximalHomeomorph_mulRight hright
  have hcb : c = b := by
    calc c = c * (η * b) := by rw [hb, mul_one]
      _ = (c * η) * b := by rw [mul_assoc]
      _ = b := by rw [hc, one_mul]
  exact ⟨⟨η, b, hb, hcb ▸ hc⟩, rfl⟩

/-- **Proposition 4(1)**: in a unital proximal ring, if `lam` is invertible and `V` is closed,
then `lam * V` is closed in `(R, τ_ζ)`. -/
theorem IsProximalRing.isClosed_setMul_singleton_left {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {lam : R} (hlam : IsUnit lam)
    {V : Set R} (hV : @IsClosed R ζ.toTopologicalSpace V) :
    @IsClosed R ζ.toTopologicalSpace (setMul {lam} V) := by
  rw [setMul_singleton_left]
  exact ((hR.isProximalHomeomorph_mulLeft hlam).isClosed_image).mpr hV

/-- **Proposition 4(2)**: in a unital proximal ring, if `lam` is invertible and `V` is closed,
then `V * lam` is closed in `(R, τ_ζ)`. -/
theorem IsProximalRing.isClosed_setMul_singleton_right {ζ : CechProximity R}
    (hR : IsProximalRing ζ) {lam : R} (hlam : IsUnit lam)
    {V : Set R} (hV : @IsClosed R ζ.toTopologicalSpace V) :
    @IsClosed R ζ.toTopologicalSpace (setMul V {lam}) := by
  rw [setMul_singleton_right]
  exact ((hR.isProximalHomeomorph_mulRight hlam).isClosed_image).mpr hV

end UnitalResults

/-! ### Direct products of proximal rings (Subsection 3.1, Proposition 5 & Corollary 3) -/

section Products

/-- **Proposition 5**: the direct product `R₁ × R₂` of two proximal rings equipped with the Leader
product proximity `ζ₁.prod ζ₂` is a proximal ring. -/
theorem IsProximalRing.prod {R₁ R₂ : Type*} [NonUnitalRing R₁] [NonUnitalRing R₂]
    {ζ₁ : CechProximity R₁} {ζ₂ : CechProximity R₂}
    (h₁ : IsProximalRing ζ₁) (h₂ : IsProximalRing ζ₂) :
    IsProximalRing (ζ₁.prod ζ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isProximalContinuous_prodMk_iff]
    exact ⟨h₁.isProximalContinuous_add.comp
        (((isProximalContinuous_fst ζ₁ ζ₂).comp (isProximalContinuous_fst _ _)).prodMk
          ((isProximalContinuous_fst ζ₁ ζ₂).comp (isProximalContinuous_snd _ _))),
      h₂.isProximalContinuous_add.comp
        (((isProximalContinuous_snd ζ₁ ζ₂).comp (isProximalContinuous_fst _ _)).prodMk
          ((isProximalContinuous_snd ζ₁ ζ₂).comp (isProximalContinuous_snd _ _)))⟩
  · rw [isProximalContinuous_prodMk_iff]
    exact ⟨h₁.isProximalContinuous_mul.comp
        (((isProximalContinuous_fst ζ₁ ζ₂).comp (isProximalContinuous_fst _ _)).prodMk
          ((isProximalContinuous_fst ζ₁ ζ₂).comp (isProximalContinuous_snd _ _))),
      h₂.isProximalContinuous_mul.comp
        (((isProximalContinuous_snd ζ₁ ζ₂).comp (isProximalContinuous_fst _ _)).prodMk
          ((isProximalContinuous_snd ζ₁ ζ₂).comp (isProximalContinuous_snd _ _)))⟩
  · rw [isProximalContinuous_prodMk_iff]
    exact ⟨h₁.isProximalContinuous_neg.comp (isProximalContinuous_fst ζ₁ ζ₂),
      h₂.isProximalContinuous_neg.comp (isProximalContinuous_snd ζ₁ ζ₂)⟩

/-- **Corollary 3**: the direct product `∀ j, R j` of any indexed
family (in particular, any finite family) of proximal rings equipped with the Leader product
proximity `CechProximity.pi ζ` is a proximal ring. -/
theorem IsProximalRing.pi {J : Type*} {R : J → Type*} [∀ j, NonUnitalRing (R j)]
    {ζ : ∀ j, CechProximity (R j)} (h : ∀ j, IsProximalRing (ζ j)) :
    IsProximalRing (CechProximity.pi ζ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isProximalContinuous_pi_iff]
    intro j
    exact (h j).isProximalContinuous_add.comp
      (((isProximalContinuous_eval ζ j).comp (isProximalContinuous_fst _ _)).prodMk
        ((isProximalContinuous_eval ζ j).comp (isProximalContinuous_snd _ _)))
  · rw [isProximalContinuous_pi_iff]
    intro j
    exact (h j).isProximalContinuous_mul.comp
      (((isProximalContinuous_eval ζ j).comp (isProximalContinuous_fst _ _)).prodMk
        ((isProximalContinuous_eval ζ j).comp (isProximalContinuous_snd _ _)))
  · rw [isProximalContinuous_pi_iff]
    intro j
    exact (h j).isProximalContinuous_neg.comp (isProximalContinuous_eval ζ j)

end Products

end Papers.arxiv_2509_01466
