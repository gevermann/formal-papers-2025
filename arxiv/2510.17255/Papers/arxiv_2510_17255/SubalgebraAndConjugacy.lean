module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Papers.arxiv_2510_17255.BasicProperties
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Subalgebra, Borel Complexity, Stone–Weierstrass, and Conjugacy Invariance

Algebraic, descriptive set-theoretic, Stone–Weierstrass, and topological conjugacy invariance
properties of expansive observables $\mathrm{Exp}(f)$ from S. Bautista, W. Jung, and
C. A. Morales, *Characterizing expansivity through $C^*$-algebras* (`arXiv:2510.17255v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17255.expansiveSubalgebra`,
  `Papers.arxiv_2510_17255.expansiveStarSubalgebra`: the $\mathbb{C}$-subalgebra and
  $\mathbb{C}$-$*$-subalgebra $\mathrm{Exp}(f) \le C(X, \mathbb{C})$, invariance under
  `observableAction`, closedness of fixed-scale slices $C_\delta(f)$, and $F_\sigma$ Borel
  complexity (`Descriptive.IsBoldfaceSigma0 2`) of $\mathrm{Exp}(f)$.
- `Papers.arxiv_2510_17255.isPseudoexpansive_iff_separatesPoints`,
  `Papers.arxiv_2510_17255.isPseudoexpansive_iff_forall_ne_exists_expansiveObservable`:
  Stone–Weierstrass characterization of pseudoexpansivity via point separation by
  $\mathrm{Exp}(f)$ on compact metric spaces.
- `Papers.arxiv_2510_17255.expansiveStarAlgEquivOfConj`,
  `Papers.arxiv_2510_17255.expansiveAlgEquivOfConj`,
  `Papers.arxiv_2510_17255.isConjugacyInvariantSubalgebraMap_expansiveSubalgebra`:
  invariance of $\mathrm{Exp}(f)$ (preserving $\mathrm{Const}(X)$) and pseudoexpansivity under
  topological conjugacy on compact pseudometric spaces.

## Source correspondence

Corresponds to `arXiv:2510.17255v1`:
- Section 1: Stone–Weierstrass point-separation characterization of pseudoexpansivity
  (lines 376–378) and conjugacy invariance of $\mathrm{Exp}$ (Theorem 2(3), lines 309–310).
- Section 2: Lemma 6 (`\label{lobo}`, lines 574–632) and Lemma 7 (`\label{wrong}`,
  lines 636–661).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics PaperLib

/-! ### Subalgebra and $F_\sigma$ Borel structure of $\mathrm{Exp}(f)$ -/

section SubalgebraAndBorelStructure

variable {X : Type*} [PseudoMetricSpace X]

/-- $0 \in \mathrm{Exp}(f)$. -/
theorem zero_mem_expansiveObservables (f : X ≃ₜ X) : (0 : C(X, ℂ)) ∈ expansiveObservables f :=
  constObservables_subset_expansiveObservables f (const_mem_constObservables 0)

/-- $1 \in \mathrm{Exp}(f)$. -/
theorem one_mem_expansiveObservables (f : X ≃ₜ X) : (1 : C(X, ℂ)) ∈ expansiveObservables f :=
  constObservables_subset_expansiveObservables f (const_mem_constObservables 1)

/-- `algebraMap ℂ C(X, ℂ) c` belongs to $\mathrm{Exp}(f)$ for every $c \in \mathbb{C}$. -/
theorem algebraMap_mem_expansiveObservables (f : X ≃ₜ X) (c : ℂ) :
    algebraMap ℂ C(X, ℂ) c ∈ expansiveObservables f :=
  constObservables_subset_expansiveObservables f (const_mem_constObservables c)

private lemma isExpansiveObservable_of_level {f : X ≃ₜ X} {φ ψ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) (hlvl : ∀ ⦃x y : X⦄, φ x = φ y → ψ x = ψ y) :
    IsExpansiveObservable f ψ := by
  obtain ⟨δ, h⟩ := isExpansiveObservable_iff.mp hφ
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp h
  exact isExpansiveObservable_iff.mpr
    ⟨δ, isExpansiveObservableWith_iff.mpr ⟨hδ, fun _ _ hxy ↦ hlvl (hexp hxy)⟩⟩

private lemma isExpansiveObservable_of_level₂ {f : X ≃ₜ X} {φ₁ φ₂ ψ : C(X, ℂ)}
    (hφ₁ : IsExpansiveObservable f φ₁) (hφ₂ : IsExpansiveObservable f φ₂)
    (hlvl : ∀ ⦃x y : X⦄, φ₁ x = φ₁ y → φ₂ x = φ₂ y → ψ x = ψ y) :
    IsExpansiveObservable f ψ := by
  obtain ⟨δ₁, h₁⟩ := isExpansiveObservable_iff.mp hφ₁
  obtain ⟨δ₂, h₂⟩ := isExpansiveObservable_iff.mp hφ₂
  obtain ⟨hδ₁, hexp₁⟩ := isExpansiveObservableWith_iff.mp h₁
  obtain ⟨hδ₂, hexp₂⟩ := isExpansiveObservableWith_iff.mp h₂
  exact isExpansiveObservable_iff.mpr ⟨min δ₁ δ₂, isExpansiveObservableWith_iff.mpr
    ⟨lt_min hδ₁ hδ₂, fun _ _ hxy ↦ hlvl
      (hexp₁ fun i ↦ (hxy i).trans (min_le_left δ₁ δ₂))
      (hexp₂ fun i ↦ (hxy i).trans (min_le_right δ₁ δ₂))⟩⟩

/-- Closure of `Papers.arxiv_2510_17255.IsExpansiveObservable` under addition. -/
theorem IsExpansiveObservable.add {f : X ≃ₜ X} {φ₁ φ₂ : C(X, ℂ)}
    (hφ₁ : IsExpansiveObservable f φ₁) (hφ₂ : IsExpansiveObservable f φ₂) :
    IsExpansiveObservable f (φ₁ + φ₂) :=
  isExpansiveObservable_of_level₂ hφ₁ hφ₂ fun _ _ e₁ e₂ ↦ by
    simp only [ContinuousMap.add_apply, e₁, e₂]

/-- $\mathrm{Exp}(f)$ is closed under addition. -/
theorem add_mem_expansiveObservables {f : X ≃ₜ X} {φ₁ φ₂ : C(X, ℂ)}
    (h₁ : φ₁ ∈ expansiveObservables f) (h₂ : φ₂ ∈ expansiveObservables f) :
    φ₁ + φ₂ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr
    ((mem_expansiveObservables_iff.mp h₁).add (mem_expansiveObservables_iff.mp h₂))

/-- Closure of `Papers.arxiv_2510_17255.IsExpansiveObservable` under complex scalar
multiplication. -/
theorem IsExpansiveObservable.smul {f : X ≃ₜ X} (c : ℂ) {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) : IsExpansiveObservable f (c • φ) :=
  isExpansiveObservable_of_level hφ fun _ _ e ↦ by simp only [ContinuousMap.smul_apply, e]

/-- $\mathrm{Exp}(f)$ is closed under complex scalar multiplication. -/
theorem smul_mem_expansiveObservables {f : X ≃ₜ X} (c : ℂ) {φ : C(X, ℂ)}
    (hφ : φ ∈ expansiveObservables f) : c • φ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr ((mem_expansiveObservables_iff.mp hφ).smul c)

/-- Closure of `Papers.arxiv_2510_17255.IsExpansiveObservable` under negation. -/
theorem IsExpansiveObservable.neg {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) : IsExpansiveObservable f (-φ) :=
  isExpansiveObservable_of_level hφ fun _ _ e ↦ by simp only [ContinuousMap.neg_apply, e]

/-- $\mathrm{Exp}(f)$ is closed under negation. -/
theorem neg_mem_expansiveObservables {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : φ ∈ expansiveObservables f) : -φ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr (mem_expansiveObservables_iff.mp hφ).neg

/-- Closure of `Papers.arxiv_2510_17255.IsExpansiveObservable` under subtraction. -/
theorem IsExpansiveObservable.sub {f : X ≃ₜ X} {φ₁ φ₂ : C(X, ℂ)}
    (hφ₁ : IsExpansiveObservable f φ₁) (hφ₂ : IsExpansiveObservable f φ₂) :
    IsExpansiveObservable f (φ₁ - φ₂) := by rw [sub_eq_add_neg]; exact hφ₁.add hφ₂.neg

/-- $\mathrm{Exp}(f)$ is closed under subtraction. -/
theorem sub_mem_expansiveObservables {f : X ≃ₜ X} {φ₁ φ₂ : C(X, ℂ)}
    (h₁ : φ₁ ∈ expansiveObservables f) (h₂ : φ₂ ∈ expansiveObservables f) :
    φ₁ - φ₂ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr
    ((mem_expansiveObservables_iff.mp h₁).sub (mem_expansiveObservables_iff.mp h₂))

/-- Closure of `Papers.arxiv_2510_17255.IsExpansiveObservable` under multiplication. -/
theorem IsExpansiveObservable.mul {f : X ≃ₜ X} {φ₁ φ₂ : C(X, ℂ)}
    (hφ₁ : IsExpansiveObservable f φ₁) (hφ₂ : IsExpansiveObservable f φ₂) :
    IsExpansiveObservable f (φ₁ * φ₂) :=
  isExpansiveObservable_of_level₂ hφ₁ hφ₂ fun _ _ e₁ e₂ ↦ by
    simp only [ContinuousMap.mul_apply, e₁, e₂]

/-- $\mathrm{Exp}(f)$ is closed under multiplication. -/
theorem mul_mem_expansiveObservables {f : X ≃ₜ X} {φ₁ φ₂ : C(X, ℂ)}
    (h₁ : φ₁ ∈ expansiveObservables f) (h₂ : φ₂ ∈ expansiveObservables f) :
    φ₁ * φ₂ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr
    ((mem_expansiveObservables_iff.mp h₁).mul (mem_expansiveObservables_iff.mp h₂))

/-- Closure of `Papers.arxiv_2510_17255.IsExpansiveObservable` under `star`. -/
theorem IsExpansiveObservable.star {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) : IsExpansiveObservable f (star φ) :=
  isExpansiveObservable_of_level hφ fun _ _ e ↦ by simp only [ContinuousMap.star_apply, e]

/-- $\mathrm{Exp}(f)$ is closed under the $C^*$-involution `star`. -/
theorem star_mem_expansiveObservables {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : φ ∈ expansiveObservables f) : star φ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr (mem_expansiveObservables_iff.mp hφ).star

/-- `Papers.arxiv_2510_17255.observableAction f k` preserves observable expansivity for all
$k \in \mathbb{Z}$. -/
theorem IsExpansiveObservable.observableAction {f : X ≃ₜ X} (k : ℤ) {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) :
    IsExpansiveObservable f (observableAction f k φ) := by
  obtain ⟨δ, h⟩ := isExpansiveObservable_iff.mp hφ
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp h
  refine isExpansiveObservable_iff.mpr
    ⟨δ, isExpansiveObservableWith_iff.mpr ⟨hδ, fun x y hxy ↦ ?_⟩⟩
  rw [observableAction_apply, observableAction_apply]
  exact hexp fun i ↦ by rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]; exact hxy _

/-- $\mathrm{Exp}(f)$ is invariant under `Papers.arxiv_2510_17255.observableAction f k` for all
$k \in \mathbb{Z}$. -/
theorem observableAction_mem_expansiveObservables {f : X ≃ₜ X} (k : ℤ) {φ : C(X, ℂ)}
    (hφ : φ ∈ expansiveObservables f) : observableAction f k φ ∈ expansiveObservables f :=
  mem_expansiveObservables_iff.mpr ((mem_expansiveObservables_iff.mp hφ).observableAction k)

/-- The $\mathbb{C}$-subalgebra $\mathrm{Exp}(f) \le C(X, \mathbb{C})$ of expansive observables. -/
noncomputable def expansiveSubalgebra (f : X ≃ₜ X) : Subalgebra ℂ C(X, ℂ) where
  carrier := expansiveObservables f
  mul_mem' h₁ h₂ := mul_mem_expansiveObservables h₁ h₂
  one_mem' := one_mem_expansiveObservables f
  add_mem' h₁ h₂ := add_mem_expansiveObservables h₁ h₂
  zero_mem' := zero_mem_expansiveObservables f
  algebraMap_mem' c := algebraMap_mem_expansiveObservables f c

lemma expansiveSubalgebra_def (f : X ≃ₜ X) :
    expansiveSubalgebra f =
      { carrier := expansiveObservables f
        mul_mem' := fun h₁ h₂ ↦ mul_mem_expansiveObservables h₁ h₂
        one_mem' := one_mem_expansiveObservables f
        add_mem' := fun h₁ h₂ ↦ add_mem_expansiveObservables h₁ h₂
        zero_mem' := zero_mem_expansiveObservables f
        algebraMap_mem' := algebraMap_mem_expansiveObservables f } := by rfl

@[simp]
theorem coe_expansiveSubalgebra (f : X ≃ₜ X) :
    (expansiveSubalgebra f : Set C(X, ℂ)) = expansiveObservables f := by rfl

@[simp, grind =]
theorem mem_expansiveSubalgebra_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    φ ∈ expansiveSubalgebra f ↔ IsExpansiveObservable f φ :=
  mem_expansiveObservables_iff

/-- The $\mathbb{C}$-$*$-subalgebra $\mathrm{Exp}(f) \le C(X, \mathbb{C})$ of expansive observables.
-/
noncomputable def expansiveStarSubalgebra (f : X ≃ₜ X) : StarSubalgebra ℂ C(X, ℂ) where
  toSubalgebra := expansiveSubalgebra f
  star_mem' h := mem_expansiveSubalgebra_iff.mpr (mem_expansiveSubalgebra_iff.mp h).star

lemma expansiveStarSubalgebra_def (f : X ≃ₜ X) :
    expansiveStarSubalgebra f =
      { toSubalgebra := expansiveSubalgebra f
        star_mem' := fun h ↦
          mem_expansiveSubalgebra_iff.mpr (mem_expansiveSubalgebra_iff.mp h).star } := by rfl

@[simp]
theorem toSubalgebra_expansiveStarSubalgebra (f : X ≃ₜ X) :
    (expansiveStarSubalgebra f).toSubalgebra = expansiveSubalgebra f := by rfl

@[simp]
theorem coe_expansiveStarSubalgebra (f : X ≃ₜ X) :
    (expansiveStarSubalgebra f : Set C(X, ℂ)) = expansiveObservables f := by rfl

@[simp, grind =]
theorem mem_expansiveStarSubalgebra_iff {f : X ≃ₜ X} {φ : C(X, ℂ)} :
    φ ∈ expansiveStarSubalgebra f ↔ IsExpansiveObservable f φ :=
  mem_expansiveSubalgebra_iff

/-- The constant subalgebra $\bot$ lies in `Papers.arxiv_2510_17255.expansiveSubalgebra f`. -/
theorem bot_le_expansiveSubalgebra (f : X ≃ₜ X) :
    (⊥ : Subalgebra ℂ C(X, ℂ)) ≤ expansiveSubalgebra f := bot_le

/-- When $f$ is two-sided expansive, `Papers.arxiv_2510_17255.expansiveSubalgebra f` equals
$\top$. -/
theorem expansiveSubalgebra_eq_top_of_isTwoSidedExpansive {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) : expansiveSubalgebra f = ⊤ := by
  apply SetLike.coe_injective
  rw [coe_expansiveSubalgebra, Algebra.coe_top]
  exact expansiveObservables_eq_univ_of_isTwoSidedExpansive hf

/-- Every fixed-scale slice $C_\delta(f)$ (`Papers.arxiv_2510_17255.expansiveObservablesWith f δ`)
is closed in $C(X, \mathbb{C})$. -/
theorem isClosed_expansiveObservablesWith (f : X ≃ₜ X) (δ : ℝ) :
    IsClosed (expansiveObservablesWith f δ) := by
  have h_eq : expansiveObservablesWith f δ =
      ⋂ (x : X) (y : X) (_ : ∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ),
        {φ : C(X, ℂ) | φ x = φ y} := by
    ext φ; simp only [mem_expansiveObservablesWith_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval_const x) (continuous_eval_const y)

/-- Exhaustion $\mathrm{Exp}(f) = \bigcup_{n \in \mathbb{N}} C_{1 / (n + 1)}(f)$ by closed slices.
-/
theorem expansiveObservables_eq_iUnion_nat (f : X ≃ₜ X) :
    expansiveObservables f = ⋃ n : ℕ, expansiveObservablesWith f (1 / ((n : ℝ) + 1)) := by
  ext φ; simp only [mem_expansiveObservables_iff, isExpansiveObservable_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨δ, hδ_with⟩
    have hδ : 0 < δ := (isExpansiveObservableWith_iff.mp hδ_with).1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ δ := by
      have hmul : 1 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (lt_trans hn (by linarith))
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    exact ⟨n, expansiveObservablesWith_anti f hle
      ((mem_expansiveObservablesWith_iff_isExpansiveObservableWith hδ).mpr hδ_with)⟩
  · rintro ⟨n, hmem⟩
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨1 / ((n : ℝ) + 1),
      (mem_expansiveObservablesWith_iff_isExpansiveObservableWith hn_pos).mp hmem⟩

/-- On any pseudometric space, $\mathrm{Exp}(f)$ is $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2`) in
$C(X, \mathbb{C})$. -/
theorem isBoldfaceSigma0_two_expansiveObservables (f : X ≃ₜ X) :
    Descriptive.IsBoldfaceSigma0 2 (expansiveObservables f) :=
  Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
    ⟨fun n ↦ expansiveObservablesWith f (1 / ((n : ℝ) + 1)),
      fun n ↦ isClosed_expansiveObservablesWith f (1 / ((n : ℝ) + 1)),
      expansiveObservables_eq_iUnion_nat f⟩

end SubalgebraAndBorelStructure

/-! ### Stone–Weierstrass characterization of pseudoexpansivity -/

section StoneWeierstrassPseudoexpansive

/-- On a metric space, if $f$ is pseudoexpansive, any $x \ne y$ are separated by some
$\varphi \in \mathrm{Exp}(f)$. -/
theorem IsPseudoexpansive.exists_expansiveObservable_ne {X : Type*} [MetricSpace X] {f : X ≃ₜ X}
    (hf : IsPseudoexpansive f) {x y : X} (hxy : x ≠ y) :
    ∃ φ ∈ expansiveObservables f, φ x ≠ φ y := by
  have hdense : Dense (expansiveObservables f) := isPseudoexpansive_iff.mp hf
  let ψ : C(X, ℂ) :=
    ⟨fun z ↦ (dist x z : ℂ), Complex.continuous_ofReal.comp (continuous_const.dist continuous_id)⟩
  have hψ_ne : ψ x ≠ ψ y := fun heq ↦ hxy (dist_eq_zero.mp
    (by simpa only [ψ, ContinuousMap.coe_mk, dist_self, Complex.ofReal_zero] using
      (Complex.ofReal_injective heq).symm))
  have hopen : IsOpen {φ : C(X, ℂ) | φ x ≠ φ y} :=
    isOpen_ne_fun (continuous_eval_const x) (continuous_eval_const y)
  obtain ⟨φ, hφ_open, hφ_exp⟩ := hdense.inter_open_nonempty _ hopen ⟨ψ, hψ_ne⟩
  exact ⟨φ, hφ_exp, hφ_open⟩

/-- On a metric space, pseudoexpansivity of $f$ implies
`(Papers.arxiv_2510_17255.expansiveSubalgebra f).SeparatesPoints`. -/
theorem IsPseudoexpansive.separatesPoints {X : Type*} [MetricSpace X] {f : X ≃ₜ X}
    (hf : IsPseudoexpansive f) : (expansiveSubalgebra f).SeparatesPoints := fun _ _ hxy ↦
  let ⟨φ, hφ_mem, hφ_ne⟩ := hf.exists_expansiveObservable_ne hxy
  ⟨⇑φ, ⟨φ, (coe_expansiveSubalgebra f).symm ▸ hφ_mem, rfl⟩, hφ_ne⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Stone–Weierstrass characterization of pseudoexpansivity on a compact metric space: $f$ is
pseudoexpansive iff `Papers.arxiv_2510_17255.expansiveSubalgebra f` separates points of $X$. -/
theorem isPseudoexpansive_iff_separatesPoints (f : X ≃ₜ X) :
    IsPseudoexpansive f ↔ (expansiveSubalgebra f).SeparatesPoints := by
  refine ⟨fun hf ↦ hf.separatesPoints, fun hsep ↦ ?_⟩
  have htop : (expansiveStarSubalgebra f).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (expansiveStarSubalgebra f) hsep
  have hcl : closure (expansiveObservables f) = Set.univ := by
    have hcoe := congrArg (SetLike.coe : StarSubalgebra ℂ C(X, ℂ) → Set C(X, ℂ)) htop
    simpa only [StarSubalgebra.topologicalClosure_coe, coe_expansiveStarSubalgebra,
      StarSubalgebra.coe_top] using hcoe
  exact isPseudoexpansive_iff.mpr (dense_iff_closure_eq.mpr hcl)

/-- On a compact metric space, $f$ is pseudoexpansive iff for every $x \ne y$ there exists
$\varphi \in \mathrm{Exp}(f)$ with $\varphi(x) \ne \varphi(y)$. -/
theorem isPseudoexpansive_iff_forall_ne_exists_expansiveObservable (f : X ≃ₜ X) :
    IsPseudoexpansive f ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ φ ∈ expansiveObservables f, φ x ≠ φ y := by
  rw [isPseudoexpansive_iff_separatesPoints]
  refine ⟨fun hsep x y hxy ↦ ?_, fun hall x y hxy ↦ ?_⟩
  · obtain ⟨_, ⟨φ, hφ, rfl⟩, hne⟩ := hsep hxy; exact ⟨φ, hφ, hne⟩
  · obtain ⟨φ, hφ, hne⟩ := hall hxy
    exact ⟨⇑φ, ⟨φ, (coe_expansiveSubalgebra f).symm ▸ hφ, rfl⟩, hne⟩

end StoneWeierstrassPseudoexpansive

/-! ### Topological conjugacy invariance of $\mathrm{Exp}(f)$ and pseudoexpansivity -/

section ConjugacyInvariance

/-- Inversion symmetry of conjugacy
$f \circ h = h \circ g \implies g \circ h^{-1} = h^{-1} \circ f$. -/
lemma conj_symm_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} {h : Y ≃ₜ X} (hconj : ∀ y : Y, f (h y) = h (g y)) (x : X) :
    g (h.symm x) = h.symm (f x) :=
  h.injective (by rw [← hconj, h.apply_symm_apply, h.apply_symm_apply])

/-- Precomposing $\varphi \in \mathrm{Exp}(f)$ with $h : Y \simeq_t X$ from a compact pseudometric
space $Y$ satisfying $f(h(y)) = h(g(y))$ yields an expansive observable of $g$. -/
theorem IsExpansiveObservable.comp_homeomorph_of_conj {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {f : X ≃ₜ X} {g : Y ≃ₜ Y} {h : Y ≃ₜ X}
    (hconj : ∀ y : Y, f (h y) = h (g y)) {φ : C(X, ℂ)} (hφ : IsExpansiveObservable f φ) :
    IsExpansiveObservable g (φ.comp ⟨h, h.continuous⟩) := by
  obtain ⟨ε, hε_with⟩ := isExpansiveObservable_iff.mp hφ
  obtain ⟨hε, hexp⟩ := isExpansiveObservableWith_iff.mp hε_with
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.continuous) ε hε
  have hsemiconj : Function.Semiconj h.toEquiv ⇑g ⇑f := fun y ↦ (hconj y).symm
  refine isExpansiveObservable_iff.mpr ⟨δ₀ / 2, isExpansiveObservableWith_iff.mpr
    ⟨half_pos hδ₀, fun z w hzw ↦ ?_⟩⟩
  have horb : ∀ i : ℤ, dist ((f ^ i) (h z)) ((f ^ i) (h w)) ≤ ε := fun i ↦ by
    have hz_eq : h ((g ^ i) z) = (f ^ i) (h z) := semiconj_homeomorph_zpow hsemiconj i z
    have hw_eq : h ((g ^ i) w) = (f ^ i) (h w) := semiconj_homeomorph_zpow hsemiconj i w
    rw [← hz_eq, ← hw_eq]; exact (huc (lt_of_le_of_lt (hzw i) (half_lt_self hδ₀))).le
  simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] using hexp horb

/-- Precomposition $\varphi \mapsto \varphi \circ h$ along $h : Y \simeq_t X$ with $f \circ h =
h \circ g$ as a $\mathbb{C}$-$*$-algebra isomorphism $\mathrm{Exp}(f) \simeq_{\star\mathrm{alg}}
\mathrm{Exp}(g)$. -/
noncomputable def expansiveStarAlgEquivOfConj {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y)
    (h : Y ≃ₜ X) (hconj : ∀ y : Y, f (h y) = h (g y)) :
    expansiveStarSubalgebra f ≃⋆ₐ[ℂ] expansiveStarSubalgebra g where
  toFun φ := ⟨(φ : C(X, ℂ)).comp ⟨h, h.continuous⟩,
    mem_expansiveStarSubalgebra_iff.mpr
      ((mem_expansiveStarSubalgebra_iff.mp φ.2).comp_homeomorph_of_conj hconj)⟩
  invFun ψ := ⟨(ψ : C(Y, ℂ)).comp ⟨h.symm, h.symm.continuous⟩,
    mem_expansiveStarSubalgebra_iff.mpr
      ((mem_expansiveStarSubalgebra_iff.mp ψ.2).comp_homeomorph_of_conj (conj_symm_eq hconj))⟩
  left_inv φ := by ext x; exact congrArg (φ : C(X, ℂ)) (h.apply_symm_apply x)
  right_inv ψ := by ext y; exact congrArg (ψ : C(Y, ℂ)) (h.symm_apply_apply y)
  map_mul' _ _ := by ext y; rfl
  map_add' _ _ := by ext y; rfl
  map_smul' _ _ := by ext y; rfl
  map_star' _ := by ext y; rfl

lemma expansiveStarAlgEquivOfConj_def {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) :
    expansiveStarAlgEquivOfConj f g h hconj =
      { toFun := fun φ ↦ ⟨(φ : C(X, ℂ)).comp ⟨h, h.continuous⟩,
          mem_expansiveStarSubalgebra_iff.mpr
            ((mem_expansiveStarSubalgebra_iff.mp φ.2).comp_homeomorph_of_conj hconj)⟩
        invFun := fun ψ ↦ ⟨(ψ : C(Y, ℂ)).comp ⟨h.symm, h.symm.continuous⟩,
          mem_expansiveStarSubalgebra_iff.mpr
            ((mem_expansiveStarSubalgebra_iff.mp ψ.2).comp_homeomorph_of_conj (conj_symm_eq hconj))⟩
        left_inv := fun φ ↦ by ext x; exact congrArg (φ : C(X, ℂ)) (h.apply_symm_apply x)
        right_inv := fun ψ ↦ by ext y; exact congrArg (ψ : C(Y, ℂ)) (h.symm_apply_apply y)
        map_mul' := fun _ _ ↦ by ext y; rfl
        map_add' := fun _ _ ↦ by ext y; rfl
        map_smul' := fun _ _ ↦ by ext y; rfl
        map_star' := fun _ ↦ by ext y; rfl } := by rfl

@[simp]
theorem coe_expansiveStarAlgEquivOfConj_apply {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y)
    (h : Y ≃ₜ X) (hconj : ∀ y : Y, f (h y) = h (g y)) (φ : expansiveStarSubalgebra f) :
    (expansiveStarAlgEquivOfConj f g h hconj φ : C(Y, ℂ)) =
      (φ : C(X, ℂ)).comp ⟨h, h.continuous⟩ := by rfl

theorem expansiveStarAlgEquivOfConj_apply {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) (φ : expansiveStarSubalgebra f) (y : Y) :
    (expansiveStarAlgEquivOfConj f g h hconj φ : C(Y, ℂ)) y = (φ : C(X, ℂ)) (h y) := by rfl

@[simp]
theorem expansiveStarAlgEquivOfConj_symm {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) :
    (expansiveStarAlgEquivOfConj f g h hconj).symm =
      expansiveStarAlgEquivOfConj g f h.symm (conj_symm_eq hconj) := by rfl

/-- `Papers.arxiv_2510_17255.expansiveStarAlgEquivOfConj` preserves constant observables. -/
theorem mem_constObservables_iff_expansiveStarAlgEquivOfConj_mem {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X) (hconj : ∀ y : Y, f (h y) = h (g y))
    (φ : expansiveStarSubalgebra f) :
    (φ : C(X, ℂ)) ∈ constObservables X ↔
      (expansiveStarAlgEquivOfConj f g h hconj φ : C(Y, ℂ)) ∈ constObservables Y := by
  rw [mem_constObservables_iff_forall_eq, mem_constObservables_iff_forall_eq]
  refine ⟨fun hconst y₁ y₂ ↦ hconst (h y₁) (h y₂), fun hconst x₁ x₂ ↦ ?_⟩
  simpa only [expansiveStarAlgEquivOfConj_apply, h.apply_symm_apply] using
    hconst (h.symm x₁) (h.symm x₂)

/-- Precomposition $\varphi \mapsto \varphi \circ h$ along $h : Y \simeq_t X$ with $f \circ h =
h \circ g$ as a $\mathbb{C}$-algebra isomorphism $\mathrm{Exp}(f) \simeq_{\mathrm{alg}}
\mathrm{Exp}(g)$. -/
noncomputable def expansiveAlgEquivOfConj {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) :
    expansiveSubalgebra f ≃ₐ[ℂ] expansiveSubalgebra g where
  toFun φ := ⟨(φ : C(X, ℂ)).comp ⟨h, h.continuous⟩,
    mem_expansiveSubalgebra_iff.mpr
      ((mem_expansiveSubalgebra_iff.mp φ.2).comp_homeomorph_of_conj hconj)⟩
  invFun ψ := ⟨(ψ : C(Y, ℂ)).comp ⟨h.symm, h.symm.continuous⟩,
    mem_expansiveSubalgebra_iff.mpr
      ((mem_expansiveSubalgebra_iff.mp ψ.2).comp_homeomorph_of_conj (conj_symm_eq hconj))⟩
  left_inv φ := by ext x; exact congrArg (φ : C(X, ℂ)) (h.apply_symm_apply x)
  right_inv ψ := by ext y; exact congrArg (ψ : C(Y, ℂ)) (h.symm_apply_apply y)
  map_mul' _ _ := by ext y; rfl
  map_add' _ _ := by ext y; rfl
  commutes' _ := by ext y; rfl

lemma expansiveAlgEquivOfConj_def {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) :
    expansiveAlgEquivOfConj f g h hconj =
      { toFun := fun φ ↦ ⟨(φ : C(X, ℂ)).comp ⟨h, h.continuous⟩,
          mem_expansiveSubalgebra_iff.mpr
            ((mem_expansiveSubalgebra_iff.mp φ.2).comp_homeomorph_of_conj hconj)⟩
        invFun := fun ψ ↦ ⟨(ψ : C(Y, ℂ)).comp ⟨h.symm, h.symm.continuous⟩,
          mem_expansiveSubalgebra_iff.mpr
            ((mem_expansiveSubalgebra_iff.mp ψ.2).comp_homeomorph_of_conj (conj_symm_eq hconj))⟩
        left_inv := fun φ ↦ by ext x; exact congrArg (φ : C(X, ℂ)) (h.apply_symm_apply x)
        right_inv := fun ψ ↦ by ext y; exact congrArg (ψ : C(Y, ℂ)) (h.symm_apply_apply y)
        map_mul' := fun _ _ ↦ by ext y; rfl
        map_add' := fun _ _ ↦ by ext y; rfl
        commutes' := fun _ ↦ by ext y; rfl } := by rfl

@[simp]
theorem coe_expansiveAlgEquivOfConj_apply {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) (φ : expansiveSubalgebra f) :
    (expansiveAlgEquivOfConj f g h hconj φ : C(Y, ℂ)) =
      (φ : C(X, ℂ)).comp ⟨h, h.continuous⟩ := by rfl

theorem expansiveAlgEquivOfConj_apply {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) (φ : expansiveSubalgebra f) (y : Y) :
    (expansiveAlgEquivOfConj f g h hconj φ : C(Y, ℂ)) y = (φ : C(X, ℂ)) (h y) := by rfl

@[simp]
theorem expansiveAlgEquivOfConj_symm {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : Y ≃ₜ X)
    (hconj : ∀ y : Y, f (h y) = h (g y)) :
    (expansiveAlgEquivOfConj f g h hconj).symm =
      expansiveAlgEquivOfConj g f h.symm (conj_symm_eq hconj) := by rfl

/-- `Papers.arxiv_2510_17255.expansiveAlgEquivOfConj` preserves constant observables. -/
theorem mem_constObservables_iff_expansiveAlgEquivOfConj_mem {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y)
    (h : Y ≃ₜ X) (hconj : ∀ y : Y, f (h y) = h (g y)) (φ : expansiveSubalgebra f) :
    (φ : C(X, ℂ)) ∈ constObservables X ↔
      (expansiveAlgEquivOfConj f g h hconj φ : C(Y, ℂ)) ∈ constObservables Y := by
  rw [mem_constObservables_iff_forall_eq, mem_constObservables_iff_forall_eq]
  refine ⟨fun hconst y₁ y₂ ↦ hconst (h y₁) (h y₂), fun hconst x₁ x₂ ↦ ?_⟩
  simpa only [expansiveAlgEquivOfConj_apply, h.apply_symm_apply] using
    hconst (h.symm x₁) (h.symm x₂)

/-- Topologically conjugate self-homeomorphisms of compact pseudometric spaces have isomorphic
$*$-subalgebras of expansive observables via a constant-preserving $*$-algebra isomorphism. -/
theorem exists_expansiveStarAlgEquiv_of_isTopologicallyConjugate {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hfg : IsTopologicallyConjugate ⇑f ⇑g) :
    ∃ E : expansiveStarSubalgebra f ≃⋆ₐ[ℂ] expansiveStarSubalgebra g,
      ∀ φ : expansiveStarSubalgebra f,
        ((φ : C(X, ℂ)) ∈ constObservables X ↔ (E φ : C(Y, ℂ)) ∈ constObservables Y) := by
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp hfg
  have hconj : ∀ y : Y, f (e.symm y) = e.symm (g y) := fun y ↦ (he.symm y).symm
  exact ⟨expansiveStarAlgEquivOfConj f g e.symm hconj,
    mem_constObservables_iff_expansiveStarAlgEquivOfConj_mem f g e.symm hconj⟩

/-- Topologically conjugate self-homeomorphisms of compact pseudometric spaces have isomorphic
subalgebras of expansive observables via a constant-preserving $\mathbb{C}$-algebra isomorphism. -/
theorem exists_expansiveAlgEquiv_of_isTopologicallyConjugate {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hfg : IsTopologicallyConjugate ⇑f ⇑g) :
    ∃ E : expansiveSubalgebra f ≃ₐ[ℂ] expansiveSubalgebra g,
      ∀ φ : expansiveSubalgebra f,
        ((φ : C(X, ℂ)) ∈ constObservables X ↔ (E φ : C(Y, ℂ)) ∈ constObservables Y) := by
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp hfg
  have hconj : ∀ y : Y, f (e.symm y) = e.symm (g y) := fun y ↦ (he.symm y).symm
  exact ⟨expansiveAlgEquivOfConj f g e.symm hconj,
    mem_constObservables_iff_expansiveAlgEquivOfConj_mem f g e.symm hconj⟩

private lemma isPseudoexpansive_of_conj {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {f : X ≃ₜ X} {g : Y ≃ₜ Y} {h : Y ≃ₜ X}
    (hconj : ∀ y : Y, f (h y) = h (g y)) (hf : IsPseudoexpansive f) :
    IsPseudoexpansive g := by
  have hdense : Dense (expansiveObservables f) := isPseudoexpansive_iff.mp hf
  let Φ : C(X, ℂ) → C(Y, ℂ) := fun φ ↦ φ.comp ⟨h, h.continuous⟩
  have hΦ_cont : Continuous Φ := ContinuousMap.continuous_precomp ⟨h, h.continuous⟩
  have hΦ_surj : Function.Surjective Φ := fun ψ ↦
    ⟨ψ.comp ⟨h.symm, h.symm.continuous⟩, by ext y; exact congrArg ψ (h.symm_apply_apply y)⟩
  have himg_sub : Φ '' expansiveObservables f ⊆ expansiveObservables g := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact mem_expansiveObservables_iff.mpr
      ((mem_expansiveObservables_iff.mp hφ).comp_homeomorph_of_conj hconj)
  exact isPseudoexpansive_iff.mpr
    ((hΦ_surj.denseRange.dense_image hΦ_cont hdense).mono himg_sub)

/-- Pseudoexpansivity is invariant under topological conjugacy on compact pseudometric spaces. -/
theorem isPseudoexpansive_iff_of_isTopologicallyConjugate {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hfg : IsTopologicallyConjugate ⇑f ⇑g) :
    IsPseudoexpansive f ↔ IsPseudoexpansive g := by
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp hfg
  have hconj : ∀ y : Y, f (e.symm y) = e.symm (g y) := fun y ↦ (he.symm y).symm
  exact ⟨isPseudoexpansive_of_conj hconj, isPseudoexpansive_of_conj (conj_symm_eq hconj)⟩

/-- On any compact pseudometric space $X$, `Papers.arxiv_2510_17255.expansiveSubalgebra` is
invariant under topological conjugacy. -/
theorem isConjugacyInvariantSubalgebraMap_expansiveSubalgebra {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] : IsConjugacyInvariantSubalgebraMap (expansiveSubalgebra (X := X)) :=
  isConjugacyInvariantSubalgebraMap_iff.mpr fun _ _ hfg ↦
    let ⟨E, _⟩ := exists_expansiveAlgEquiv_of_isTopologicallyConjugate hfg
    ⟨E⟩

end ConjugacyInvariance

end Papers.arxiv_2510_17255
