module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265, https://arxiv.org/abs/2508.14265, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14265.Defs
public import PaperLib.Combinatorics.BooleanFunction.FourConcatenation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# $\mathcal{M}$-Subspaces and Completed Maiorana–McFarland Membership of Four-Concatenations

This module formalizes the structural classification of $\mathcal{M}$-subspaces of canonical
Boolean four-concatenations $f = f_1 \parallel f_2 \parallel f_3 \parallel f_4$ and the resulting
criteria for membership and non-membership in the completed Maiorana–McFarland class
$\mathcal{M}^\#$ from Sections 3.2 and 4.3 of Kudin, Pasalic, Polujan, Zhang, and Zhao, *"Almost
Maiorana-McFarland bent functions"* (`arXiv:2508.14265`), under standard Lean axioms:

1. **Generator criterion for $\mathcal{M}$-subspaces and horizontal slice embeddings**:
   `isMSubspace_span_iff`, `isMSubspace_sup_iff`, `isMSubspace_sup_span_singleton_iff`, and the
   canonical subspace embeddings `fourConcatZeroSubspace` ($V \times \{(0, 0)\} \le
   \mathbb{F}_2^{n+2}$) and `evenFourConcatZeroSubspace` ($V \times \{(0, 0)\} \le
   \mathbb{F}_2^{2(m+1)}$).
2. **Classification of $\mathcal{M}$-subspaces of four-concatenations**:
   general subspace classification `isMSubspace_fourConcat_iff` and
   `isMSubspace_evenFourConcat_iff`, together with the $(k + 2)$-dimensional classification
   `isMSubspace_fourConcat_of_finrank_eq_add_two_iff` and
   `isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff`.
3. **Completed Maiorana–McFarland criteria for bent four-concatenations**:
   `evenFourConcat_mem_mmCompletedClass_iff` and `evenFourConcat_not_mem_mmCompletedClass_iff` for
   general bent four-concatenations on $\mathbb{F}_2^{2(m+1)}$ ($m \ge 1$), plus
   `isBentZMod2_evenFourConcat_ghg_add_one`,
   `evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff`, and
   `mem_mmCompletedClass_of_evenFourConcat_ghg_add_one_mem` for concatenations of the form
   $g \parallel h \parallel g \parallel (h + 1)$.

## Main declarations

- `Papers.arxiv_2508_14265.isMSubspace_span_iff`,
  `Papers.arxiv_2508_14265.isMSubspace_sup_iff`,
  `Papers.arxiv_2508_14265.isMSubspace_sup_span_singleton_iff`.
- `Papers.arxiv_2508_14265.fourConcatZeroLinearMap`,
  `Papers.arxiv_2508_14265.fourConcatZeroSubspace`,
  `Papers.arxiv_2508_14265.fourConcatVec_mem_fourConcatZeroSubspace_iff`,
  `Papers.arxiv_2508_14265.finrank_fourConcatZeroSubspace`,
  `Papers.arxiv_2508_14265.evenFourConcatZeroLinearMap`,
  `Papers.arxiv_2508_14265.evenFourConcatZeroSubspace`,
  `Papers.arxiv_2508_14265.evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff`,
  `Papers.arxiv_2508_14265.finrank_evenFourConcatZeroSubspace`.
- `Papers.arxiv_2508_14265.isMSubspace_fourConcat_iff`,
  `Papers.arxiv_2508_14265.isMSubspace_fourConcat_of_finrank_eq_add_two_iff`,
  `Papers.arxiv_2508_14265.isMSubspace_evenFourConcat_iff`,
  `Papers.arxiv_2508_14265.isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff`.
- `Papers.arxiv_2508_14265.erratum_thm49_literal_item_b_false`,
  `Papers.arxiv_2508_14265.erratum_thm49_literal_item_e_false`.
- `Papers.arxiv_2508_14265.evenFourConcat_mem_mmCompletedClass_iff`,
  `Papers.arxiv_2508_14265.evenFourConcat_not_mem_mmCompletedClass_iff`.
- `Papers.arxiv_2508_14265.isBentZMod2_evenFourConcat_ghg_add_one`,
  `Papers.arxiv_2508_14265.evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff`,
  `Papers.arxiv_2508_14265.mem_mmCompletedClass_of_evenFourConcat_ghg_add_one_mem`.

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265`):

- Section 2.1 concatenation convention (L380–381): `BooleanFunction.fourConcat`,
  `BooleanFunction.evenFourConcat`, `fourConcatZeroSubspace`, `evenFourConcatZeroSubspace`.
- Corollary 3.12 (`\label{cor: 4concatenationoutsideMM}`, L672–692):
  `evenFourConcat_not_mem_mmCompletedClass_iff`, `evenFourConcat_mem_mmCompletedClass_iff`.
- Theorem 4.7 (`\label{th: insideMMgh(5valued)}`, L938–939):
  `isBentZMod2_evenFourConcat_ghg_add_one`,
  `evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff`,
  `mem_mmCompletedClass_of_evenFourConcat_ghg_add_one_mem`.
- Theorem 4.9 (`\label{th: formofMsubspaces4concatenation}`, L952–966, repaired):
  `isMSubspace_fourConcat_of_finrank_eq_add_two_iff`,
  `isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff`, `isMSubspace_fourConcat_iff`.

## Formalization Notes

- **Erratum 1 (Theorem 4.9 items b, c, and e, L956–959 and L962, `arXiv:2508.14265`)**:
  Section 2.1 (L380–381) defines $f = f_1 \parallel f_2 \parallel f_3 \parallel f_4$ using
  big-endian last-two-bit indexing $f(x, 0, 0) = f_1(x)$, $f(x, 0, 1) = f_2(x)$,
  $f(x, 1, 0) = f_3(x)$, and $f(x, 1, 1) = f_4(x)$. Under this convention, $(a, 0, 1)$ pairs
  fibers $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$
  ($D_v f_1 + D_v f_2^a = D_v f_3 + D_v f_4^a = 0$), whereas $(a, 1, 0)$ pairs fibers
  $1 \leftrightarrow 3$ and $2 \leftrightarrow 4$
  ($D_v f_1 + D_v f_3^a = D_v f_2 + D_v f_4^a = 0$). In Theorem 4.9, items b) and c) swap the
  generators $(a, 1, 0)$ and $(a, 0, 1)$, and item e) writes
  $W = \langle V \times \{(0, 0)\}, (a, 0, 1), (b, 1, 0) \rangle$ instead of
  $W = \langle V \times \{(0, 0)\}, (a, 1, 0), (b, 0, 1) \rangle$ while pairing $a$ with
  $(1 \leftrightarrow 3, 2 \leftrightarrow 4)$ and $b$ with
  $(1 \leftrightarrow 2, 3 \leftrightarrow 4)$. Explicit counterexamples on $\mathbb{F}_2^2$
  refuting literal items b) and e) (while confirming the repaired statements) are proved in
  `erratum_thm49_literal_item_b_false` and `erratum_thm49_literal_item_e_false`. Note that
  Corollary 3.12 (L672–692) quantifies existentially over $a$ and $(a, b)$ without naming the
  transversal generators and is completely unaffected.
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

/-! ### Generator Criterion for $\mathcal{M}$-Subspaces and Span Dimension Lemmas -/

private lemma secondDeriv_add_left_apply {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] (u₁ u₂ w : V) (f : V → W) (x : V) :
    secondDeriv (u₁ + u₂) w f x = secondDeriv u₁ w f (x + u₂) + secondDeriv u₂ w f x := by
  simp only [secondDeriv_apply]
  have h1 : x + u₂ + w + u₁ = x + w + (u₁ + u₂) := by abel
  have h2 : x + u₂ + u₁ = x + (u₁ + u₂) := by abel
  have h3 : x + u₂ + w = x + w + u₂ := by abel
  rw [h1, h2, h3]
  symm
  calc
    (f (x + w + (u₁ + u₂)) + f (x + (u₁ + u₂)) + f (x + w + u₂) + f (x + u₂)) +
        (f (x + w + u₂) + f (x + u₂) + f (x + w) + f x)
      = (f (x + w + (u₁ + u₂)) + f (x + (u₁ + u₂)) + f (x + w) + f x) +
          (f (x + w + u₂) + f (x + w + u₂)) + (f (x + u₂) + f (x + u₂)) := by abel
    _ = f (x + w + (u₁ + u₂)) + f (x + (u₁ + u₂)) + f (x + w) + f x := by
          rw [add_self_zmod2, add_self_zmod2, add_zero, add_zero]

private def zeroSecondDerivSubmodule {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (f : V → W) (w : V) : Submodule (ZMod 2) V where
  carrier := {u : V | secondDeriv u w f = 0}
  zero_mem' := secondDeriv_zero_left w f
  add_mem' {u₁ u₂} hu₁ hu₂ := by
    ext x
    rw [secondDeriv_add_left_apply, hu₁, hu₂, Pi.zero_apply, Pi.zero_apply, add_zero]
  smul_mem' c {u} hu := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [zero_smul, secondDeriv_zero_left]
    · simpa [one_smul] using hu

/-- Over $\mathbb{F}_2$, the linear span of a subset $S \subseteq V$ is an $\mathcal{M}$-subspace
of $f : V \to W$ if and only if $D_a D_b f = 0$ for all generators $a, b \in S$. -/
theorem isMSubspace_span_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {f : V → W} {S : Set V} :
    IsMSubspace f (Submodule.span (ZMod 2) S) ↔
      ∀ a ∈ S, ∀ b ∈ S, secondDeriv a b f = 0 := by
  rw [isMSubspace_iff]
  refine ⟨fun h a ha b hb ↦ h a (Submodule.subset_span ha) b (Submodule.subset_span hb), ?_⟩
  intro hS a ha b hb
  have h1 : ∀ w ∈ S, Submodule.span (ZMod 2) S ≤ zeroSecondDerivSubmodule f w :=
    fun w hw ↦ Submodule.span_le.mpr fun u hu ↦ hS u hu w hw
  have h2 : Submodule.span (ZMod 2) S ≤ zeroSecondDerivSubmodule f a :=
    Submodule.span_le.mpr fun w hw ↦ by
      change secondDeriv w a f = 0
      rw [secondDeriv_comm]
      exact h1 w hw ha
  rw [secondDeriv_comm]
  exact h2 hb

/-- Over $\mathbb{F}_2$, a sum $U_1 \sqcup U_2$ of two subspaces is an $\mathcal{M}$-subspace of
$f$ if and only if $U_1$ and $U_2$ are $\mathcal{M}$-subspaces of $f$ and $D_a D_b f = 0$ for all
$a \in U_1$ and $b \in U_2$. -/
theorem isMSubspace_sup_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {f : V → W} {U₁ U₂ : Submodule (ZMod 2) V} :
    IsMSubspace f (U₁ ⊔ U₂) ↔
      IsMSubspace f U₁ ∧ IsMSubspace f U₂ ∧
        ∀ a ∈ U₁, ∀ b ∈ U₂, secondDeriv a b f = 0 := by
  have hsup : U₁ ⊔ U₂ = Submodule.span (ZMod 2) ((U₁ : Set V) ∪ (U₂ : Set V)) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [hsup, isMSubspace_span_iff, isMSubspace_iff, isMSubspace_iff]
  constructor
  · intro h
    refine ⟨fun a ha b hb ↦ h a (Or.inl ha) b (Or.inl hb),
      fun a ha b hb ↦ h a (Or.inr ha) b (Or.inr hb),
      fun a ha b hb ↦ h a (Or.inl ha) b (Or.inr hb)⟩
  · rintro ⟨h₁, h₂, h₁₂⟩ a (ha | ha) b (hb | hb)
    · exact h₁ a ha b hb
    · exact h₁₂ a ha b hb
    · rw [secondDeriv_comm]; exact h₁₂ b hb a ha
    · exact h₂ a ha b hb

private lemma mem_span_singleton_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {g x : M} :
    x ∈ Submodule.span (ZMod 2) ({g} : Set M) ↔ x = 0 ∨ x = g := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- Adjoining a single vector $g \in V$ to a subspace $U \le V$ over $\mathbb{F}_2$ yields an
$\mathcal{M}$-subspace of $f$ if and only if $U$ is an $\mathcal{M}$-subspace of $f$ and
$D_v D_g f = 0$ for every $v \in U$. -/
theorem isMSubspace_sup_span_singleton_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {f : V → W} {U : Submodule (ZMod 2) V} {g : V} :
    IsMSubspace f (U ⊔ Submodule.span (ZMod 2) {g}) ↔
      IsMSubspace f U ∧ ∀ v ∈ U, secondDeriv v g f = 0 := by
  rw [isMSubspace_sup_iff, isMSubspace_span_iff]
  constructor
  · rintro ⟨hU, _, hmix⟩
    exact ⟨hU, fun v hv ↦ hmix v hv g (Submodule.subset_span (Set.mem_singleton g))⟩
  · rintro ⟨hU, hvg⟩
    refine ⟨hU, ?_, ?_⟩
    · intro a ha b hb
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      exact secondDeriv_self g f
    · intro v hv b hb
      rcases mem_span_singleton_zmod2.mp hb with rfl | rfl
      · exact secondDeriv_zero_right v f
      · exact hvg v hv

private lemma finrank_sup_span_singleton_of_notMem {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    (U : Submodule (ZMod 2) M) {g : M} (hg : g ∉ U) :
    Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) U + 1 := by
  have hg0 : g ≠ 0 := fun h0 ↦ hg (h0 ▸ U.zero_mem)
  have hinf : U ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases mem_span_singleton_zmod2.mp hx.2 with rfl | rfl
    · exact Submodule.zero_mem ⊥
    · exact False.elim (hg hx.1)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {g})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hg0] at hsum
  exact hsum

/-! ### Horizontal Subspace Embeddings $V \times \{(0, 0)\}$ -/

/-- Linear injection $\mathbb{F}_2^n \to \mathbb{F}_2^{n+2}$ sending $x \mapsto (x, 0, 0)$. -/
def fourConcatZeroLinearMap (n : ℕ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 2) → ZMod 2) where
  toFun x := fourConcatVec x 0 0
  map_add' x y := by simp [add_fourConcatVec]
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

lemma fourConcatZeroLinearMap_def (n : ℕ) :
    (fourConcatZeroLinearMap n : (Fin n → ZMod 2) → (Fin (n + 2) → ZMod 2)) =
      fun x ↦ fourConcatVec x 0 0 := by rfl

@[simp, grind =] lemma fourConcatZeroLinearMap_apply {n : ℕ} (x : Fin n → ZMod 2) :
    fourConcatZeroLinearMap n x = fourConcatVec x 0 0 := by rfl

theorem fourConcatZeroLinearMap_injective (n : ℕ) :
    Function.Injective (fourConcatZeroLinearMap n) := by
  intro x y h
  exact (fourConcatVec_inj.mp h).1

/-- Horizontal slice subspace $V \times \{(0, 0)\} \le \mathbb{F}_2^{n+2}$ associated with a
subspace $V \le \mathbb{F}_2^n$. -/
def fourConcatZeroSubspace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin (n + 2) → ZMod 2) :=
  V.map (fourConcatZeroLinearMap n)

lemma fourConcatZeroSubspace_def {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    fourConcatZeroSubspace V = V.map (fourConcatZeroLinearMap n) := by rfl

@[simp, grind =] theorem fourConcatVec_mem_fourConcatZeroSubspace_iff {n : ℕ}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {x : Fin n → ZMod 2} {z₁ z₂ : ZMod 2} :
    fourConcatVec x z₁ z₂ ∈ fourConcatZeroSubspace V ↔ x ∈ V ∧ z₁ = 0 ∧ z₂ = 0 := by
  rw [fourConcatZeroSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, heq⟩
    rw [fourConcatZeroLinearMap_apply, fourConcatVec_inj] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨hy, rfl, rfl⟩
  · rintro ⟨hx, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem mem_fourConcatZeroSubspace_iff {n : ℕ}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {z : Fin (n + 2) → ZMod 2} :
    z ∈ fourConcatZeroSubspace V ↔
      fourConcatHead z ∈ V ∧ fourConcatBit1 z = 0 ∧ fourConcatBit2 z = 0 := by
  conv_lhs => rw [← fourConcatVec_eta z]
  exact fourConcatVec_mem_fourConcatZeroSubspace_iff

@[simp] theorem finrank_fourConcatZeroSubspace {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (fourConcatZeroSubspace V) = Module.finrank (ZMod 2) V := by
  rw [fourConcatZeroSubspace_def]
  exact (Submodule.equivMapOfInjective (fourConcatZeroLinearMap n)
    (fourConcatZeroLinearMap_injective n) V).finrank_eq.symm

/-- Even-dimension linear injection $\mathbb{F}_2^{2m} \to \mathbb{F}_2^{2(m+1)}$ sending
$x \mapsto (x, 0, 0)$. -/
def evenFourConcatZeroLinearMap (m : ℕ) :
    (Fin (2 * m) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * (m + 1)) → ZMod 2) where
  toFun x := evenFourConcatVec x 0 0
  map_add' x y := by simp [add_evenFourConcatVec]
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

lemma evenFourConcatZeroLinearMap_def (m : ℕ) :
    (evenFourConcatZeroLinearMap m : (Fin (2 * m) → ZMod 2) → (Fin (2 * (m + 1)) → ZMod 2)) =
      fun x ↦ evenFourConcatVec x 0 0 := by rfl

@[simp, grind =] lemma evenFourConcatZeroLinearMap_apply {m : ℕ} (x : Fin (2 * m) → ZMod 2) :
    evenFourConcatZeroLinearMap m x = evenFourConcatVec x 0 0 := by rfl

theorem evenFourConcatZeroLinearMap_injective (m : ℕ) :
    Function.Injective (evenFourConcatZeroLinearMap m) := by
  intro x y h
  exact (evenFourConcatVec_inj.mp h).1

/-- Even-dimension horizontal slice subspace $V \times \{(0, 0)\} \le \mathbb{F}_2^{2(m+1)}$
associated with a subspace $V \le \mathbb{F}_2^{2m}$. -/
def evenFourConcatZeroSubspace {m : ℕ} (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2) :=
  V.map (evenFourConcatZeroLinearMap m)

lemma evenFourConcatZeroSubspace_def {m : ℕ} (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    evenFourConcatZeroSubspace V = V.map (evenFourConcatZeroLinearMap m) := by rfl

@[simp, grind =] theorem evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff {m : ℕ}
    {V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    {x : Fin (2 * m) → ZMod 2} {z₁ z₂ : ZMod 2} :
    evenFourConcatVec x z₁ z₂ ∈ evenFourConcatZeroSubspace V ↔ x ∈ V ∧ z₁ = 0 ∧ z₂ = 0 := by
  rw [evenFourConcatZeroSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, heq⟩
    rw [evenFourConcatZeroLinearMap_apply, evenFourConcatVec_inj] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨hy, rfl, rfl⟩
  · rintro ⟨hx, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩

@[simp] theorem finrank_evenFourConcatZeroSubspace {m : ℕ}
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    Module.finrank (ZMod 2) (evenFourConcatZeroSubspace V) = Module.finrank (ZMod 2) V := by
  rw [evenFourConcatZeroSubspace_def]
  exact (Submodule.equivMapOfInjective (evenFourConcatZeroLinearMap m)
    (evenFourConcatZeroLinearMap_injective m) V).finrank_eq.symm

/-! ### Classification of $\mathcal{M}$-Subspaces of Four-Concatenations -/

private lemma smul_fourConcatVec {n : ℕ} (c : ZMod 2) (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    c • fourConcatVec x z₁ z₂ = fourConcatVec (c • x) (c * z₁) (c * z₂) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

private lemma fourConcat_eq_zero_iff {n : ℕ} {g₁ g₂ g₃ g₄ : (Fin n → ZMod 2) → ZMod 2} :
    fourConcat g₁ g₂ g₃ g₄ = 0 ↔ g₁ = 0 ∧ g₂ = 0 ∧ g₃ = 0 ∧ g₄ = 0 := by
  rw [funext_iff, forall_fourConcat_iff]
  simp [funext_iff]

private lemma firstDeriv_translateMap_apply {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (v a : V) (φ : V → W) (x : V) :
    firstDeriv v (translateMap a φ) x = firstDeriv v φ (x + a) := by
  simp only [firstDeriv_apply, translateMap_apply, add_right_comm x v a]

private lemma fourConcat_deriv_pair_eq_zero_iff {n : ℕ} {v a : Fin n → ZMod 2}
    {g h : (Fin n → ZMod 2) → ZMod 2} :
    ((fun x ↦ firstDeriv v h (x + a) + firstDeriv v g x) = 0 ∧
      (fun x ↦ firstDeriv v g (x + a) + firstDeriv v h x) = 0) ↔
      firstDeriv v g + firstDeriv v (translateMap a h) = 0 := by
  constructor
  · rintro ⟨h1, _⟩
    ext x
    have hx := congrFun h1 x
    simp only [Pi.add_apply, Pi.zero_apply, firstDeriv_translateMap_apply] at hx ⊢
    rwa [add_comm]
  · intro hsum
    refine ⟨?_, ?_⟩
    · ext x
      have hx := congrFun hsum x
      simp only [Pi.add_apply, Pi.zero_apply, firstDeriv_translateMap_apply] at hx ⊢
      rwa [add_comm]
    · ext x
      have hx := congrFun hsum (x + a)
      simp only [Pi.add_apply, Pi.zero_apply, firstDeriv_translateMap_apply,
        add_assoc, add_self_zmod2, add_zero] at hx ⊢
      exact hx

private lemma isMSubspace_fourConcat_fourConcatZeroSubspace_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    IsMSubspace (fourConcat f₁ f₂ f₃ f₄) (fourConcatZeroSubspace V) ↔
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V := by
  simp only [isMSubspace_iff]
  constructor
  · intro h
    refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩ <;>
    · have huv := h (fourConcatVec u 0 0) (by simp [hu]) (fourConcatVec v 0 0) (by simp [hv])
      rw [secondDeriv_fourConcat_zero_zero, fourConcat_eq_zero_iff] at huv
      tauto
  · rintro ⟨h₁, h₂, h₃, h₄⟩ z₁ hz₁ z₂ hz₂
    rw [mem_fourConcatZeroSubspace_iff] at hz₁ hz₂
    conv_lhs => rw [← fourConcatVec_eta z₁, ← fourConcatVec_eta z₂]
    rw [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2, secondDeriv_fourConcat_zero_zero,
      fourConcat_eq_zero_iff]
    exact ⟨h₁ _ hz₁.1 _ hz₂.1, h₂ _ hz₁.1 _ hz₂.1, h₃ _ hz₁.1 _ hz₂.1, h₄ _ hz₁.1 _ hz₂.1⟩

private lemma secondDeriv_fourConcat_zero_one_eq_zero_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2} {v a : Fin n → ZMod 2} :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 0 1) (fourConcat f₁ f₂ f₃ f₄) = 0 ↔
      firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
        firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0 := by
  rw [secondDeriv_fourConcat_zero_zero_zero_one, fourConcat_eq_zero_iff]
  have h12 := fourConcat_deriv_pair_eq_zero_iff (v := v) (a := a) (g := f₁) (h := f₂)
  have h34 := fourConcat_deriv_pair_eq_zero_iff (v := v) (a := a) (g := f₃) (h := f₄)
  tauto

private lemma secondDeriv_fourConcat_one_zero_eq_zero_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2} {v a : Fin n → ZMod 2} :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 1 0) (fourConcat f₁ f₂ f₃ f₄) = 0 ↔
      firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
        firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 := by
  rw [secondDeriv_fourConcat_zero_zero_one_zero, fourConcat_eq_zero_iff]
  have h13 := fourConcat_deriv_pair_eq_zero_iff (v := v) (a := a) (g := f₁) (h := f₃)
  have h24 := fourConcat_deriv_pair_eq_zero_iff (v := v) (a := a) (g := f₂) (h := f₄)
  tauto

private lemma secondDeriv_fourConcat_one_one_eq_zero_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2} {v a : Fin n → ZMod 2} :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 1 1) (fourConcat f₁ f₂ f₃ f₄) = 0 ↔
      firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
        firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0 := by
  rw [secondDeriv_fourConcat_zero_zero_one_one, fourConcat_eq_zero_iff]
  have h14 := fourConcat_deriv_pair_eq_zero_iff (v := v) (a := a) (g := f₁) (h := f₄)
  have h23 := fourConcat_deriv_pair_eq_zero_iff (v := v) (a := a) (g := f₂) (h := f₃)
  tauto

private lemma secondDeriv_fourConcat_one_zero_zero_one_eq_zero_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2} {a b : Fin n → ZMod 2} :
    secondDeriv (fourConcatVec a 1 0) (fourConcatVec b 0 1) (fourConcat f₁ f₂ f₃ f₄) = 0 ↔
      ∀ x : Fin n → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0 := by
  rw [secondDeriv_comm]
  constructor
  · intro h x
    have hx := congrFun h (fourConcatVec x 0 0)
    rw [secondDeriv_fourConcat_zero_one_one_zero_zero_zero, Pi.zero_apply] at hx
    rwa [add_right_comm x b a] at hx
  · intro h
    apply funext
    rw [forall_fourConcat_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [secondDeriv_fourConcat_zero_one_one_zero_apply, Pi.zero_apply]
      simpa [add_right_comm _ a b] using h x
    · rw [secondDeriv_fourConcat_zero_one_one_zero_apply, Pi.zero_apply]
      simpa [add_right_comm _ a b] using h (x + b)
    · rw [secondDeriv_fourConcat_zero_one_one_zero_apply, Pi.zero_apply]
      simpa [add_right_comm _ a b] using h (x + a)
    · rw [secondDeriv_fourConcat_zero_one_one_zero_apply, Pi.zero_apply]
      simpa [add_right_comm _ a b] using h (x + b + a)

private def fourConcatTailLinearMap (n : ℕ) :
    (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun z := (fourConcatBit1 z, fourConcatBit2 z)
  map_add' _ _ := by ext <;> rfl
  map_smul' c _ := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

private lemma eq_fourConcatZeroSubspace_sup_single_of_forall_tail {n : ℕ}
    {W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)}
    {a : Fin n → ZMod 2} {t₁ t₂ : ZMod 2}
    (haW : fourConcatVec a t₁ t₂ ∈ W)
    (htail : ∀ z ∈ W, ∃ c : ZMod 2, fourConcatBit1 z = c * t₁ ∧ fourConcatBit2 z = c * t₂) :
    W = fourConcatZeroSubspace (W.comap (fourConcatZeroLinearMap n)) ⊔
      Submodule.span (ZMod 2) {fourConcatVec a t₁ t₂} := by
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) := W.comap (fourConcatZeroLinearMap n)
  have hVW : fourConcatZeroSubspace V ≤ W := by
    rintro z ⟨x, hx, rfl⟩; exact hx
  refine le_antisymm ?_ (sup_le hVW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haW)))
  intro z hzW
  obtain ⟨c, hc1, hc2⟩ := htail z hzW
  let x := fourConcatHead z
  have hz_eq : z = fourConcatVec x (c * t₁) (c * t₂) := by
    rw [← hc1, ← hc2, fourConcatVec_eta]
  have hz0 : fourConcatVec (x + c • a) 0 0 ∈ W := by
    have hlin : z + c • fourConcatVec a t₁ t₂ ∈ W := W.add_mem hzW (W.smul_mem c haW)
    have hvec : z + c • fourConcatVec a t₁ t₂ = fourConcatVec (x + c • a) 0 0 := by
      rw [hz_eq, smul_fourConcatVec, add_fourConcatVec, add_self_zmod2, add_self_zmod2]
    rwa [hvec] at hlin
  have hxV : fourConcatVec (x + c • a) 0 0 ∈ fourConcatZeroSubspace V := by
    rw [fourConcatVec_mem_fourConcatZeroSubspace_iff]
    exact ⟨hz0, rfl, rfl⟩
  have hsum_mem : fourConcatVec (x + c • a) 0 0 + c • fourConcatVec a t₁ t₂ ∈
      fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a t₁ t₂} :=
    Submodule.add_mem_sup hxV
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
  have hsum_eq : fourConcatVec (x + c • a) 0 0 + c • fourConcatVec a t₁ t₂ = z := by
    rw [hz_eq, smul_fourConcatVec, add_fourConcatVec]
    simp [add_assoc, add_self_zmod2]
  rwa [hsum_eq] at hsum_mem

private lemma decompose_subspace_fourConcat {n : ℕ}
    (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)) :
    let V : Submodule (ZMod 2) (Fin n → ZMod 2) := W.comap (fourConcatZeroLinearMap n)
    (W = fourConcatZeroSubspace V) ∨
    (∃ a : Fin n → ZMod 2,
      W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 0 1}) ∨
    (∃ a : Fin n → ZMod 2,
      W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 0}) ∨
    (∃ a : Fin n → ZMod 2,
      W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 1}) ∨
    (∃ a b : Fin n → ZMod 2,
      W = fourConcatZeroSubspace V ⊔
        Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}) := by
  intro V
  have hVW : fourConcatZeroSubspace V ≤ W := by rintro z ⟨x, hx, rfl⟩; exact hx
  let T : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := W.map (fourConcatTailLinearMap n)
  have hmemT : ∀ u₁ u₂ : ZMod 2,
      (u₁, u₂) ∈ T ↔ ∃ a : Fin n → ZMod 2, fourConcatVec a u₁ u₂ ∈ W := by
    intro u₁ u₂
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hzW, htail⟩
      have hb1 : fourConcatBit1 z = u₁ := congrArg Prod.fst htail
      have hb2 : fourConcatBit2 z = u₂ := congrArg Prod.snd htail
      exact ⟨fourConcatHead z, by rw [← hb1, ← hb2, fourConcatVec_eta]; exact hzW⟩
    · rintro ⟨a, haW⟩
      exact ⟨fourConcatVec a u₁ u₂, haW, by simp [fourConcatTailLinearMap]⟩
  by_cases h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ T
  · obtain ⟨b, hbW⟩ := (hmemT 0 1).mp h01
    by_cases h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ T
    · obtain ⟨a, haW⟩ := (hmemT 1 0).mp h10
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, le_antisymm ?_ ?_⟩)))
      · intro z hzW
        let u₁ := fourConcatBit1 z
        let u₂ := fourConcatBit2 z
        let x := fourConcatHead z
        have hz_eq : z = fourConcatVec x u₁ u₂ := (fourConcatVec_eta z).symm
        have hz0 : fourConcatVec (x + u₁ • a + u₂ • b) 0 0 ∈ W := by
          have hlin : z + u₁ • fourConcatVec a 1 0 + u₂ • fourConcatVec b 0 1 ∈ W :=
            W.add_mem (W.add_mem hzW (W.smul_mem u₁ haW)) (W.smul_mem u₂ hbW)
          have hvec : z + u₁ • fourConcatVec a 1 0 + u₂ • fourConcatVec b 0 1 =
              fourConcatVec (x + u₁ • a + u₂ • b) 0 0 := by
            rw [hz_eq, smul_fourConcatVec, smul_fourConcatVec, add_fourConcatVec,
              add_fourConcatVec]
            simp [add_self_zmod2, add_assoc]
          rwa [hvec] at hlin
        have hxV : fourConcatVec (x + u₁ • a + u₂ • b) 0 0 ∈ fourConcatZeroSubspace V := by
          rw [fourConcatVec_mem_fourConcatZeroSubspace_iff]; exact ⟨hz0, rfl, rfl⟩
        have hspan_a : u₁ • fourConcatVec a 1 0 ∈
            Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1} :=
          Submodule.smul_mem _ u₁ (Submodule.subset_span (by simp))
        have hspan_b : u₂ • fourConcatVec b 0 1 ∈
            Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1} :=
          Submodule.smul_mem _ u₂ (Submodule.subset_span (by simp))
        have hsum_mem : fourConcatVec (x + u₁ • a + u₂ • b) 0 0 +
            (u₁ • fourConcatVec a 1 0 + u₂ • fourConcatVec b 0 1) ∈
            fourConcatZeroSubspace V ⊔
              Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1} :=
          Submodule.add_mem_sup hxV (Submodule.add_mem _ hspan_a hspan_b)
        have hsum_eq : fourConcatVec (x + u₁ • a + u₂ • b) 0 0 +
            (u₁ • fourConcatVec a 1 0 + u₂ • fourConcatVec b 0 1) = z := by
          rw [hz_eq, smul_fourConcatVec, smul_fourConcatVec, add_fourConcatVec, add_fourConcatVec]
          congr 1
          · calc (x + u₁ • a + u₂ • b) + (u₁ • a + u₂ • b)
                = x + (u₁ • a + u₁ • a) + (u₂ • b + u₂ • b) := by abel
              _ = x := by simp [add_self_zmod2]
          · simp
          · simp
        rwa [hsum_eq] at hsum_mem
      · refine sup_le hVW (Submodule.span_le.mpr ?_)
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact haW
        · rw [Set.mem_singleton_iff.mp hw]; exact hbW
    · refine Or.inr (Or.inl ⟨b, eq_fourConcatZeroSubspace_sup_single_of_forall_tail hbW ?_⟩)
      intro z hzW
      have htail : (fourConcatBit1 z, fourConcatBit2 z) ∈ T := Submodule.mem_map_of_mem hzW
      refine ⟨fourConcatBit2 z, ?_, (mul_one _).symm⟩
      rw [mul_zero]
      rcases zmod2_eq_zero_or_one (fourConcatBit1 z) with hb1 | hb1
      · exact hb1
      · exfalso
        rcases zmod2_eq_zero_or_one (fourConcatBit2 z) with hb2 | hb2
        · rw [hb1, hb2] at htail; exact h10 htail
        · rw [hb1, hb2] at htail
          have hsum := T.add_mem htail h01
          rw [show ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) by decide] at hsum
          exact h10 hsum
  · by_cases h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ T
    · obtain ⟨a, haW⟩ := (hmemT 1 0).mp h10
      refine Or.inr (Or.inr (Or.inl
        ⟨a, eq_fourConcatZeroSubspace_sup_single_of_forall_tail haW ?_⟩))
      intro z hzW
      have htail : (fourConcatBit1 z, fourConcatBit2 z) ∈ T := Submodule.mem_map_of_mem hzW
      refine ⟨fourConcatBit1 z, (mul_one _).symm, ?_⟩
      rw [mul_zero]
      rcases zmod2_eq_zero_or_one (fourConcatBit2 z) with hb2 | hb2
      · exact hb2
      · exfalso
        rcases zmod2_eq_zero_or_one (fourConcatBit1 z) with hb1 | hb1
        · rw [hb1, hb2] at htail; exact h01 htail
        · rw [hb1, hb2] at htail
          have hsum := T.add_mem htail h10
          rw [show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide] at hsum
          exact h01 hsum
    · by_cases h11 : ((1 : ZMod 2), (1 : ZMod 2)) ∈ T
      · obtain ⟨a, haW⟩ := (hmemT 1 1).mp h11
        refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, eq_fourConcatZeroSubspace_sup_single_of_forall_tail haW ?_⟩)))
        intro z hzW
        have htail : (fourConcatBit1 z, fourConcatBit2 z) ∈ T := Submodule.mem_map_of_mem hzW
        refine ⟨fourConcatBit1 z, (mul_one _).symm, ?_⟩
        rw [mul_one]
        rcases zmod2_eq_zero_or_one (fourConcatBit1 z) with hb1 | hb1 <;>
          rcases zmod2_eq_zero_or_one (fourConcatBit2 z) with hb2 | hb2
        · rw [hb1, hb2]
        · exfalso; rw [hb1, hb2] at htail; exact h01 htail
        · exfalso; rw [hb1, hb2] at htail; exact h10 htail
        · rw [hb1, hb2]
      · refine Or.inl (le_antisymm ?_ hVW)
        intro z hzW
        have htail : (fourConcatBit1 z, fourConcatBit2 z) ∈ T := Submodule.mem_map_of_mem hzW
        have hb0 : fourConcatBit1 z = 0 ∧ fourConcatBit2 z = 0 := by
          rcases zmod2_eq_zero_or_one (fourConcatBit1 z) with hb1 | hb1 <;>
            rcases zmod2_eq_zero_or_one (fourConcatBit2 z) with hb2 | hb2
          · exact ⟨hb1, hb2⟩
          · exfalso; rw [hb1, hb2] at htail; exact h01 htail
          · exfalso; rw [hb1, hb2] at htail; exact h10 htail
          · exfalso; rw [hb1, hb2] at htail; exact h11 htail
        rw [mem_fourConcatZeroSubspace_iff]
        refine ⟨?_, hb0.1, hb0.2⟩
        change fourConcatVec (fourConcatHead z) 0 0 ∈ W
        have hz0 : fourConcatVec (fourConcatHead z) 0 0 = z := by
          conv_rhs => rw [← fourConcatVec_eta z, hb0.1, hb0.2]
        rwa [hz0]

private lemma finrank_fourConcatZeroSubspace_sup_single {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2)
    {z₁ z₂ : ZMod 2} (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    Module.finrank (ZMod 2)
        ↥(fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a z₁ z₂}) =
      Module.finrank (ZMod 2) V + 1 := by
  have hnot : fourConcatVec a z₁ z₂ ∉ fourConcatZeroSubspace V := by
    rw [fourConcatVec_mem_fourConcatZeroSubspace_iff]
    rintro ⟨_, rfl, rfl⟩
    rcases hz with h1 | h2 <;> exact False.elim (by tauto)
  rw [finrank_sup_span_singleton_of_notMem _ hnot, finrank_fourConcatZeroSubspace]

private lemma finrank_fourConcatZeroSubspace_sup_pair {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2) :
    Module.finrank (ZMod 2)
        ↥(fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}) =
      Module.finrank (ZMod 2) V + 2 := by
  have hspan : Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1} =
      Submodule.span (ZMod 2) {fourConcatVec a 1 0} ⊔
        Submodule.span (ZMod 2) {fourConcatVec b 0 1} := Submodule.span_insert _ _
  rw [hspan, ← sup_assoc]
  have hnot : fourConcatVec b 0 1 ∉
      fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 0} := by
    intro hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, hu, w, hw, huw⟩
    have hu2 : fourConcatBit2 u = 0 := (mem_fourConcatZeroSubspace_iff.mp hu).2.2
    have hw2 : fourConcatBit2 w = 0 := by
      rcases mem_span_singleton_zmod2.mp hw with rfl | rfl <;> simp
    have hbit := congrArg fourConcatBit2 huw
    rw [fourConcatBit2_add, hu2, hw2, add_zero, fourConcatBit2_fourConcatVec] at hbit
    exact zero_ne_one hbit
  rw [finrank_sup_span_singleton_of_notMem _ hnot,
    finrank_fourConcatZeroSubspace_sup_single V a (Or.inl one_ne_zero)]

private lemma isMSubspace_fourConcat_sup_two_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {a b : Fin n → ZMod 2} :
    IsMSubspace (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}) ↔
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin n → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) := by
  have hspan : Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1} =
      Submodule.span (ZMod 2) {fourConcatVec a 1 0} ⊔
        Submodule.span (ZMod 2) {fourConcatVec b 0 1} := Submodule.span_insert _ _
  rw [hspan, ← sup_assoc, isMSubspace_sup_span_singleton_iff, isMSubspace_sup_span_singleton_iff,
    isMSubspace_fourConcat_fourConcatZeroSubspace_iff]
  constructor
  · rintro ⟨⟨⟨h₁, h₂, h₃, h₄⟩, hva⟩, hwb⟩
    refine ⟨h₁, h₂, h₃, h₄, fun v hv ↦ ?_, ?_⟩
    · have ha := secondDeriv_fourConcat_one_zero_eq_zero_iff.mp
        (hva (fourConcatVec v 0 0) (by simp [hv]))
      have hb := secondDeriv_fourConcat_zero_one_eq_zero_iff.mp
        (hwb (fourConcatVec v 0 0) (Submodule.mem_sup_left (by simp [hv])))
      exact ⟨ha.1, ha.2, hb.1, hb.2⟩
    · exact secondDeriv_fourConcat_one_zero_zero_one_eq_zero_iff.mp
        (hwb (fourConcatVec a 1 0) (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  · rintro ⟨h₁, h₂, h₃, h₄, hvab, hab⟩
    refine ⟨⟨⟨h₁, h₂, h₃, h₄⟩, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · rw [mem_fourConcatZeroSubspace_iff] at hz
      conv_lhs => rw [← fourConcatVec_eta z]
      rw [hz.2.1, hz.2.2, secondDeriv_fourConcat_one_zero_eq_zero_iff]
      exact ⟨(hvab _ hz.1).1, (hvab _ hz.1).2.1⟩
    · rw [Submodule.mem_sup] at hz
      rcases hz with ⟨u, hu, w, hw, rfl⟩
      have hu_eq : secondDeriv u (fourConcatVec b 0 1) (fourConcat f₁ f₂ f₃ f₄) = 0 := by
        rw [mem_fourConcatZeroSubspace_iff] at hu
        conv_lhs => rw [← fourConcatVec_eta u]
        rw [hu.2.1, hu.2.2, secondDeriv_fourConcat_zero_one_eq_zero_iff]
        exact ⟨(hvab _ hu.1).2.2.1, (hvab _ hu.1).2.2.2⟩
      have hw_eq : secondDeriv w (fourConcatVec b 0 1) (fourConcat f₁ f₂ f₃ f₄) = 0 := by
        rcases mem_span_singleton_zmod2.mp hw with rfl | rfl
        · exact secondDeriv_zero_left _ _
        · exact secondDeriv_fourConcat_one_zero_zero_one_eq_zero_iff.mpr hab
      ext z₀
      rw [secondDeriv_add_left_apply, hu_eq, hw_eq]
      simp

/-- Complete classification of arbitrary $\mathcal{M}$-subspaces $W \le \mathbb{F}_2^{n+2}$ of a
canonical four-concatenation $f_1 \parallel f_2 \parallel f_3 \parallel f_4$ according to the
projection of $W$ onto the final two coordinates. -/
theorem isMSubspace_fourConcat_iff {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)} :
    IsMSubspace (fourConcat f₁ f₂ f₃ f₄) W ↔
      (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        W = fourConcatZeroSubspace V) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 0 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 0}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0) ∧
        W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin n → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
        W = fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}) := by
  constructor
  · intro hW
    let V : Submodule (ZMod 2) (Fin n → ZMod 2) := W.comap (fourConcatZeroLinearMap n)
    rcases decompose_subspace_fourConcat W with
      hWa | ⟨a, hWb⟩ | ⟨a, hWc⟩ | ⟨a, hWd⟩ | ⟨a, b, hWe⟩
    · rw [hWa, isMSubspace_fourConcat_fourConcatZeroSubspace_iff] at hW
      exact Or.inl ⟨V, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hWa⟩
    · rw [hWb, isMSubspace_sup_span_singleton_iff,
        isMSubspace_fourConcat_fourConcatZeroSubspace_iff] at hW
      refine Or.inr (Or.inl ⟨V, a, hW.1.1, hW.1.2.1, hW.1.2.2.1, hW.1.2.2.2, fun v hv ↦ ?_, hWb⟩)
      exact secondDeriv_fourConcat_zero_one_eq_zero_iff.mp
        (hW.2 (fourConcatVec v 0 0)
          (fourConcatVec_mem_fourConcatZeroSubspace_iff.mpr ⟨hv, rfl, rfl⟩))
    · rw [hWc, isMSubspace_sup_span_singleton_iff,
        isMSubspace_fourConcat_fourConcatZeroSubspace_iff] at hW
      refine Or.inr (Or.inr (Or.inl
        ⟨V, a, hW.1.1, hW.1.2.1, hW.1.2.2.1, hW.1.2.2.2, fun v hv ↦ ?_, hWc⟩))
      exact secondDeriv_fourConcat_one_zero_eq_zero_iff.mp
        (hW.2 (fourConcatVec v 0 0)
          (fourConcatVec_mem_fourConcatZeroSubspace_iff.mpr ⟨hv, rfl, rfl⟩))
    · rw [hWd, isMSubspace_sup_span_singleton_iff,
        isMSubspace_fourConcat_fourConcatZeroSubspace_iff] at hW
      refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨V, a, hW.1.1, hW.1.2.1, hW.1.2.2.1, hW.1.2.2.2, fun v hv ↦ ?_, hWd⟩)))
      exact secondDeriv_fourConcat_one_one_eq_zero_iff.mp
        (hW.2 (fourConcatVec v 0 0)
          (fourConcatVec_mem_fourConcatZeroSubspace_iff.mpr ⟨hv, rfl, rfl⟩))
    · rw [hWe, isMSubspace_fourConcat_sup_two_iff] at hW
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨V, a, b, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2, hWe⟩)))
  · rintro (⟨V, h₁, h₂, h₃, h₄, rfl⟩ |
      ⟨V, a, h₁, h₂, h₃, h₄, hv, rfl⟩ |
      ⟨V, a, h₁, h₂, h₃, h₄, hv, rfl⟩ |
      ⟨V, a, h₁, h₂, h₃, h₄, hv, rfl⟩ |
      ⟨V, a, b, h₁, h₂, h₃, h₄, hv, hab, rfl⟩)
    · exact isMSubspace_fourConcat_fourConcatZeroSubspace_iff.mpr ⟨h₁, h₂, h₃, h₄⟩
    · rw [isMSubspace_sup_span_singleton_iff, isMSubspace_fourConcat_fourConcatZeroSubspace_iff]
      refine ⟨⟨h₁, h₂, h₃, h₄⟩, fun z hz ↦ ?_⟩
      rw [mem_fourConcatZeroSubspace_iff] at hz
      conv_lhs => rw [← fourConcatVec_eta z]
      rw [hz.2.1, hz.2.2, secondDeriv_fourConcat_zero_one_eq_zero_iff]
      exact hv _ hz.1
    · rw [isMSubspace_sup_span_singleton_iff, isMSubspace_fourConcat_fourConcatZeroSubspace_iff]
      refine ⟨⟨h₁, h₂, h₃, h₄⟩, fun z hz ↦ ?_⟩
      rw [mem_fourConcatZeroSubspace_iff] at hz
      conv_lhs => rw [← fourConcatVec_eta z]
      rw [hz.2.1, hz.2.2, secondDeriv_fourConcat_one_zero_eq_zero_iff]
      exact hv _ hz.1
    · rw [isMSubspace_sup_span_singleton_iff, isMSubspace_fourConcat_fourConcatZeroSubspace_iff]
      refine ⟨⟨h₁, h₂, h₃, h₄⟩, fun z hz ↦ ?_⟩
      rw [mem_fourConcatZeroSubspace_iff] at hz
      conv_lhs => rw [← fourConcatVec_eta z]
      rw [hz.2.1, hz.2.2, secondDeriv_fourConcat_one_one_eq_zero_iff]
      exact hv _ hz.1
    · exact isMSubspace_fourConcat_sup_two_iff.mpr ⟨h₁, h₂, h₃, h₄, hv, hab⟩

/-- Structural classification of $(k + 2)$-dimensional $\mathcal{M}$-subspaces $W \le
\mathbb{F}_2^{n+2}$ of a four-concatenation $f_1 \parallel f_2 \parallel f_3 \parallel f_4$
under the big-endian indexing $f(x, 0, 0) = f_1(x)$, $f(x, 0, 1) = f_2(x)$,
$f(x, 1, 0) = f_3(x)$, and $f(x, 1, 1) = f_4(x)$. -/
theorem isMSubspace_fourConcat_of_finrank_eq_add_two_iff {n k : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = k + 2) :
    IsMSubspace (fourConcat f₁ f₂ f₃ f₄) W ↔
      (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) V = k + 2 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        W = fourConcatZeroSubspace V) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        Module.finrank (ZMod 2) V = k + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 0 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        Module.finrank (ZMod 2) V = k + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 0}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        Module.finrank (ZMod 2) V = k + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0) ∧
        W = fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        Module.finrank (ZMod 2) V = k ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin n → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
        W = fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}) := by
  rw [isMSubspace_fourConcat_iff]
  constructor
  · rintro (⟨V, h₁, h₂, h₃, h₄, hW_eq⟩ |
      ⟨V, a, h₁, h₂, h₃, h₄, hv, hW_eq⟩ |
      ⟨V, a, h₁, h₂, h₃, h₄, hv, hW_eq⟩ |
      ⟨V, a, h₁, h₂, h₃, h₄, hv, hW_eq⟩ |
      ⟨V, a, b, h₁, h₂, h₃, h₄, hv, hab, hW_eq⟩)
    · have hdim : Module.finrank (ZMod 2) V = k + 2 := by
        rw [hW_eq, finrank_fourConcatZeroSubspace] at hW
        exact hW
      exact Or.inl ⟨V, hdim, h₁, h₂, h₃, h₄, hW_eq⟩
    · have hdim : Module.finrank (ZMod 2) V = k + 1 := by
        have hsup := finrank_fourConcatZeroSubspace_sup_single V a (z₁ := 0) (z₂ := 1)
          (Or.inr one_ne_zero)
        rw [hW_eq, hsup] at hW
        omega
      exact Or.inr (Or.inl ⟨V, a, hdim, h₁, h₂, h₃, h₄, hv, hW_eq⟩)
    · have hdim : Module.finrank (ZMod 2) V = k + 1 := by
        have hsup := finrank_fourConcatZeroSubspace_sup_single V a (z₁ := 1) (z₂ := 0)
          (Or.inl one_ne_zero)
        rw [hW_eq, hsup] at hW
        omega
      exact Or.inr (Or.inr (Or.inl ⟨V, a, hdim, h₁, h₂, h₃, h₄, hv, hW_eq⟩))
    · have hdim : Module.finrank (ZMod 2) V = k + 1 := by
        have hsup := finrank_fourConcatZeroSubspace_sup_single V a (z₁ := 1) (z₂ := 1)
          (Or.inl one_ne_zero)
        rw [hW_eq, hsup] at hW
        omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨V, a, hdim, h₁, h₂, h₃, h₄, hv, hW_eq⟩)))
    · have hdim : Module.finrank (ZMod 2) V = k := by
        have hsup := finrank_fourConcatZeroSubspace_sup_pair V a b
        rw [hW_eq, hsup] at hW
        omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V, a, b, hdim, h₁, h₂, h₃, h₄, hv, hab, hW_eq⟩)))
  · rintro (⟨V, _, h₁, h₂, h₃, h₄, hW_eq⟩ |
      ⟨V, a, _, h₁, h₂, h₃, h₄, hv, hW_eq⟩ |
      ⟨V, a, _, h₁, h₂, h₃, h₄, hv, hW_eq⟩ |
      ⟨V, a, _, h₁, h₂, h₃, h₄, hv, hW_eq⟩ |
      ⟨V, a, b, _, h₁, h₂, h₃, h₄, hv, hab, hW_eq⟩)
    · exact Or.inl ⟨V, h₁, h₂, h₃, h₄, hW_eq⟩
    · exact Or.inr (Or.inl ⟨V, a, h₁, h₂, h₃, h₄, hv, hW_eq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨V, a, h₁, h₂, h₃, h₄, hv, hW_eq⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨V, a, h₁, h₂, h₃, h₄, hv, hW_eq⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V, a, b, h₁, h₂, h₃, h₄, hv, hab, hW_eq⟩)))

/-! ### Even-Dimension Classification on $\mathbb{F}_2^{2(m+1)}$ -/

private def evenSuccLinearEquiv (m : ℕ) :
    (Fin (2 * m + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (m + 1)) → ZMod 2) :=
  finCastLinearEquiv (by omega)

private lemma evenSuccLinearEquiv_fourConcatVec {m : ℕ} (x : Fin (2 * m) → ZMod 2)
    (z₁ z₂ : ZMod 2) :
    evenSuccLinearEquiv m (fourConcatVec x z₁ z₂) = evenFourConcatVec x z₁ z₂ := by
  ext i; simp [evenSuccLinearEquiv, finCastLinearEquiv_apply, evenFourConcatVec_def]

private lemma evenFourConcat_eq_comp_evenSuccLinearEquiv_symm {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ =
      fun z ↦ fourConcat f₁ f₂ f₃ f₄ ((evenSuccLinearEquiv m).symm z) := by
  ext z
  rw [evenFourConcat_def, evenVecFourConcat_def, fourConcat_def]
  congr 1

private lemma map_evenSuccLinearEquiv_fourConcatZeroSubspace {m : ℕ}
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    (fourConcatZeroSubspace V).map (evenSuccLinearEquiv m).toLinearMap =
      evenFourConcatZeroSubspace V := by
  rw [fourConcatZeroSubspace_def, evenFourConcatZeroSubspace_def, ← Submodule.map_comp]
  congr 1

private lemma isMSubspace_evenFourConcat_iff_map_symm {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2)) :
    IsMSubspace (evenFourConcat f₁ f₂ f₃ f₄) W ↔
      IsMSubspace (fourConcat f₁ f₂ f₃ f₄)
        (W.map (evenSuccLinearEquiv m).symm.toLinearMap) := by
  rw [evenFourConcat_eq_comp_evenSuccLinearEquiv_symm, isMSubspace_iff, isMSubspace_iff]
  constructor
  · intro h a ha b hb
    rcases Submodule.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Submodule.mem_map.mp hb with ⟨b', hb', rfl⟩
    ext x
    have hab := congrFun (h a' ha' b' hb') (evenSuccLinearEquiv m x)
    simpa [secondDeriv_apply, map_add] using hab
  · intro h a ha b hb
    ext z
    have hab := congrFun
      (h ((evenSuccLinearEquiv m).symm a) (Submodule.mem_map_of_mem ha)
        ((evenSuccLinearEquiv m).symm b) (Submodule.mem_map_of_mem hb))
      ((evenSuccLinearEquiv m).symm z)
    simpa [secondDeriv_apply, map_add] using hab

private lemma map_symm_eq_iff {m : ℕ}
    {W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2)}
    {U : Submodule (ZMod 2) (Fin (2 * m + 2) → ZMod 2)} :
    W.map (evenSuccLinearEquiv m).symm.toLinearMap = U ↔
      W = U.map (evenSuccLinearEquiv m).toLinearMap := by
  constructor
  · rintro rfl
    rw [← Submodule.map_comp]
    have hid : (evenSuccLinearEquiv m).toLinearMap.comp
        (evenSuccLinearEquiv m).symm.toLinearMap = LinearMap.id := by
      ext z; simp
    rw [hid, Submodule.map_id]
  · rintro rfl
    rw [← Submodule.map_comp]
    have hid : (evenSuccLinearEquiv m).symm.toLinearMap.comp
        (evenSuccLinearEquiv m).toLinearMap = LinearMap.id := by
      ext z; simp
    rw [hid, Submodule.map_id]

/-- Complete classification of arbitrary $\mathcal{M}$-subspaces $W \le \mathbb{F}_2^{2(m+1)}$ of
an even-dimension four-concatenation $f_1 \parallel f_2 \parallel f_3 \parallel f_4$. -/
theorem isMSubspace_evenFourConcat_iff {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2)} :
    IsMSubspace (evenFourConcat f₁ f₂ f₃ f₄) W ↔
      (∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        W = evenFourConcatZeroSubspace V) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 0 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 0}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a b : Fin (2 * m) → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin (2 * m) → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1}) := by
  rw [isMSubspace_evenFourConcat_iff_map_symm, isMSubspace_fourConcat_iff]
  simp only [map_symm_eq_iff, Submodule.map_sup, LinearMap.map_span, Set.image_singleton,
    Set.image_insert_eq, map_evenSuccLinearEquiv_fourConcatZeroSubspace, LinearEquiv.coe_coe,
    evenSuccLinearEquiv_fourConcatVec]

/-- Structural classification of $(k + 2)$-dimensional $\mathcal{M}$-subspaces
$W \le \mathbb{F}_2^{2(m+1)}$ of an even-dimension four-concatenation
$f_1 \parallel f_2 \parallel f_3 \parallel f_4$. -/
theorem isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff {m k : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = k + 2) :
    IsMSubspace (evenFourConcat f₁ f₂ f₃ f₄) W ↔
      (∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = k + 2 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        W = evenFourConcatZeroSubspace V) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = k + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 0 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = k + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 0}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = k + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a b : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = k ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin (2 * m) → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
        W = evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1}) := by
  have hW' : Module.finrank (ZMod 2)
      (W.map (evenSuccLinearEquiv m).symm.toLinearMap) = k + 2 := by
    rwa [LinearEquiv.finrank_map_eq]
  rw [isMSubspace_evenFourConcat_iff_map_symm,
    isMSubspace_fourConcat_of_finrank_eq_add_two_iff hW']
  simp only [map_symm_eq_iff, Submodule.map_sup, LinearMap.map_span, Set.image_singleton,
    Set.image_insert_eq, map_evenSuccLinearEquiv_fourConcatZeroSubspace, LinearEquiv.coe_coe,
    evenSuccLinearEquiv_fourConcatVec]

private lemma finrank_evenFourConcatZeroSubspace_sup_single {m : ℕ}
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2)
    {z₁ z₂ : ZMod 2} (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    Module.finrank (ZMod 2)
        ↥(evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a z₁ z₂}) =
      Module.finrank (ZMod 2) V + 1 := by
  have hnot : evenFourConcatVec a z₁ z₂ ∉ evenFourConcatZeroSubspace V := by
    rw [evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff]
    rintro ⟨_, rfl, rfl⟩
    rcases hz with h1 | h2 <;> exact False.elim (by tauto)
  rw [finrank_sup_span_singleton_of_notMem _ hnot, finrank_evenFourConcatZeroSubspace]

private lemma finrank_evenFourConcatZeroSubspace_sup_pair {m : ℕ}
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a b : Fin (2 * m) → ZMod 2) :
    Module.finrank (ZMod 2)
        ↥(evenFourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1}) =
      Module.finrank (ZMod 2) V + 2 := by
  have hmap : evenFourConcatZeroSubspace V ⊔
      Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1} =
      (fourConcatZeroSubspace V ⊔
        Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}).map
        (evenSuccLinearEquiv m).toLinearMap := by
    simp [Submodule.map_sup, LinearMap.map_span,
      map_evenSuccLinearEquiv_fourConcatZeroSubspace, evenSuccLinearEquiv_fourConcatVec]
  rw [hmap, LinearEquiv.finrank_map_eq, finrank_fourConcatZeroSubspace_sup_pair]

/-! ### Explicit Counterexamples to Unrepaired Transversal Generators on $\mathbb{F}_2^2$ -/

/-- Counterexample on $\mathbb{F}_2^2$ ($n = 2$, $k = 0$) showing that under the big-endian
concatenation convention $(x, 0, 1) \mapsto f_2(x)$ and $(x, 1, 0) \mapsto f_3(x)$, pairing the
fiber-derivative condition $D_v f_1 + D_v f_2^a = D_v f_3 + D_v f_4^a = 0$ with generator
$(a, 1, 0)$ fails to produce an $\mathcal{M}$-subspace of
$f_1 \parallel f_2 \parallel f_3 \parallel f_4$, whereas adjoining the repaired generator
$(a, 0, 1)$ yields a $2$-dimensional $\mathcal{M}$-subspace. -/
theorem erratum_thm49_literal_item_b_false :
    ∃ (f₁ f₂ f₃ f₄ : (Fin 2 → ZMod 2) → ZMod 2)
      (V : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (a : Fin 2 → ZMod 2),
      Module.finrank (ZMod 2) V = 1 ∧
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
      (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
        firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∧
      IsMSubspace (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 0 1}) ∧
      ¬ IsMSubspace (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec a 1 0}) := by
  let f₁ : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  let f₂ : (Fin 2 → ZMod 2) → ZMod 2 := f₁
  let f₃ : (Fin 2 → ZMod 2) → ZMod 2 := 0
  let f₄ : (Fin 2 → ZMod 2) → ZMod 2 := 0
  let e₀ : Fin 2 → ZMod 2 := ![1, 0]
  let V : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := congrFun h 0
    exact one_ne_zero h0
  have hdimV : Module.finrank (ZMod 2) V = 1 := finrank_span_singleton he₀
  have hMV : ∀ g : (Fin 2 → ZMod 2) → ZMod 2, IsMSubspace g V :=
    fun g ↦ isMSubspace_of_finrank_le_one g V (by rw [hdimV])
  have hderiv : ∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap 0 f₂) = 0 ∧
      firstDeriv v f₃ + firstDeriv v (translateMap 0 f₄) = 0 := by
    intro v _
    simp [f₂, f₃, f₄, translateMap_zero, add_self_zmod2]
  refine ⟨f₁, f₂, f₃, f₄, V, 0, hdimV, hMV f₁, hMV f₂, hMV f₃, hMV f₄, hderiv, ?_, ?_⟩
  · exact isMSubspace_fourConcat_iff.mpr
      (Or.inr (Or.inl ⟨V, 0, hMV f₁, hMV f₂, hMV f₃, hMV f₄, hderiv, rfl⟩))
  · intro hbad
    have hu : fourConcatVec e₀ 0 0 ∈
        fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec 0 1 0} :=
      Submodule.mem_sup_left (by simp [V])
    have hw : fourConcatVec 0 1 0 ∈
        fourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {fourConcatVec 0 1 0} :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have hval := congrFun (hbad _ hu _ hw) (fourConcatVec ![0, 1] 0 0)
    rw [secondDeriv_fourConcat_zero_zero_one_zero, fourConcat_fourConcatVec_zero_zero,
      Pi.zero_apply] at hval
    have hcalc : firstDeriv e₀ f₃ (![0, 1] + 0) + firstDeriv e₀ f₁ ![0, 1] = 1 := by
      simp [firstDeriv_apply, f₁, f₃, e₀]
    exact one_ne_zero (hcalc.symm.trans hval)

/-- Counterexample on $\mathbb{F}_2^2$ ($n = 2$, $k = 1$) showing that in the two-bit extension
case where $a$ pairs $(1 \leftrightarrow 3, 2 \leftrightarrow 4)$ and $b$ pairs
$(1 \leftrightarrow 2, 3 \leftrightarrow 4)$, adjoining $(a, 0, 1)$ and $(b, 1, 0)$ fails to
produce an $\mathcal{M}$-subspace of $f_1 \parallel f_2 \parallel f_3 \parallel f_4$, whereas
adjoining the repaired generators $(a, 1, 0)$ and $(b, 0, 1)$ yields a $3$-dimensional
$\mathcal{M}$-subspace. -/
theorem erratum_thm49_literal_item_e_false :
    ∃ (f₁ f₂ f₃ f₄ : (Fin 2 → ZMod 2) → ZMod 2)
      (V : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (a b : Fin 2 → ZMod 2),
      a ≠ b ∧
      Module.finrank (ZMod 2) V = 1 ∧
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
      (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
        firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
        firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
        firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
      (∀ x : Fin 2 → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
      IsMSubspace (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec a 1 0, fourConcatVec b 0 1}) ∧
      ¬ IsMSubspace (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec a 0 1, fourConcatVec b 1 0}) := by
  let f₁ : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  let f₂ : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * (x 1 + 1)
  let f₃ : (Fin 2 → ZMod 2) → ZMod 2 := f₁
  let f₄ : (Fin 2 → ZMod 2) → ZMod 2 := f₂
  let e₀ : Fin 2 → ZMod 2 := ![1, 0]
  let b : Fin 2 → ZMod 2 := ![0, 1]
  let V : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  have he₀ : e₀ ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  have hab_ne : (0 : Fin 2 → ZMod 2) ≠ b := by
    intro h
    exact zero_ne_one (congrFun h 1)
  have hdimV : Module.finrank (ZMod 2) V = 1 := finrank_span_singleton he₀
  have hMV : ∀ g : (Fin 2 → ZMod 2) → ZMod 2, IsMSubspace g V :=
    fun g ↦ isMSubspace_of_finrank_le_one g V (by rw [hdimV])
  have htb : translateMap b f₂ = f₁ := by
    ext x
    simp [translateMap_apply, f₁, f₂, b, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
  have hderiv : ∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap 0 f₃) = 0 ∧
      firstDeriv v f₂ + firstDeriv v (translateMap 0 f₄) = 0 ∧
      firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
      firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0 := by
    intro v _
    simp [f₃, f₄, htb, translateMap_zero, add_self_zmod2]
  have hquad : ∀ x : Fin 2 → ZMod 2, f₁ x + f₂ (x + b) + f₃ (x + 0) + f₄ (x + 0 + b) = 0 := by
    intro x
    have hxb : f₂ (x + b) = f₁ x := congrFun htb x
    simp [f₃, f₄, hxb, add_self_zmod2]
  refine ⟨f₁, f₂, f₃, f₄, V, 0, b, hab_ne, hdimV,
    hMV f₁, hMV f₂, hMV f₃, hMV f₄, hderiv, hquad, ?_, ?_⟩
  · exact isMSubspace_fourConcat_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨V, 0, b, hMV f₁, hMV f₂, hMV f₃, hMV f₄, hderiv, hquad, rfl⟩))))
  · intro hbad
    have hu : fourConcatVec e₀ 0 0 ∈
        fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec 0 0 1, fourConcatVec b 1 0} :=
      Submodule.mem_sup_left (by simp [V])
    have hw : fourConcatVec 0 0 1 ∈
        fourConcatZeroSubspace V ⊔
          Submodule.span (ZMod 2) {fourConcatVec 0 0 1, fourConcatVec b 1 0} :=
      Submodule.mem_sup_right (Submodule.subset_span (by simp))
    have hval := congrFun (hbad _ hu _ hw) (fourConcatVec 0 0 0)
    rw [secondDeriv_fourConcat_zero_zero_zero_one, fourConcat_fourConcatVec_zero_zero,
      Pi.zero_apply] at hval
    have hcalc : firstDeriv e₀ f₂ (0 + 0) + firstDeriv e₀ f₁ 0 = 1 := by
      simp [firstDeriv_apply, f₁, f₂, e₀]
    exact one_ne_zero (hcalc.symm.trans hval)

/-! ### Completed Maiorana–McFarland Criteria for Bent Four-Concatenations -/

/-- Necessary and sufficient condition for a bent four-concatenation
$f_1 \parallel f_2 \parallel f_3 \parallel f_4$ on $\mathbb{F}_2^{2(m+1)}$ ($m \ge 1$) to belong
to the completed Maiorana–McFarland class $\mathcal{M}^\#$, expressed purely in terms of common
$\mathcal{M}$-subspaces of $f_1, f_2, f_3, f_4$ of dimension $m + 1$, $m$, or $m - 1$. -/
theorem evenFourConcat_mem_mmCompletedClass_iff {m : ℕ} (hm : 1 ≤ m)
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 (evenFourConcat f₁ f₂ f₃ f₄)) :
    evenFourConcat f₁ f₂ f₃ f₄ ∈ mmCompletedClass (m + 1) ↔
      (∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        ((∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
            firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∨
          (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
            firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∨
          (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
            firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0))) ∨
      (∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a b : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m - 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin (2 * m) → ZMod 2,
          f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0)) := by
  rw [dillon_mem_mmCompletedClass_iff hf]
  have hm2 : (m - 1) + 2 = m + 1 := by omega
  have hm1 : (m - 1) + 1 = m := by omega
  constructor
  · rintro ⟨W, hdimW, hMW⟩
    have hdimW' : Module.finrank (ZMod 2) W = (m - 1) + 2 := by omega
    rcases (isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff hdimW').mp hMW with
      ⟨V, hV, h₁, h₂, h₃, h₄, _⟩ |
      ⟨V, a, hV, h₁, h₂, h₃, h₄, hv, _⟩ |
      ⟨V, a, hV, h₁, h₂, h₃, h₄, hv, _⟩ |
      ⟨V, a, hV, h₁, h₂, h₃, h₄, hv, _⟩ |
      ⟨V, a, b, hV, h₁, h₂, h₃, h₄, hv, hab, _⟩
    · rw [hm2] at hV; exact Or.inl ⟨V, hV, h₁, h₂, h₃, h₄⟩
    · rw [hm1] at hV; exact Or.inr (Or.inl ⟨V, a, hV, h₁, h₂, h₃, h₄, Or.inl hv⟩)
    · rw [hm1] at hV; exact Or.inr (Or.inl ⟨V, a, hV, h₁, h₂, h₃, h₄, Or.inr (Or.inl hv)⟩)
    · rw [hm1] at hV; exact Or.inr (Or.inl ⟨V, a, hV, h₁, h₂, h₃, h₄, Or.inr (Or.inr hv)⟩)
    · exact Or.inr (Or.inr ⟨V, a, b, hV, h₁, h₂, h₃, h₄, hv, hab⟩)
  · rintro (⟨V, hV, h₁, h₂, h₃, h₄⟩ |
      ⟨V, a, hV, h₁, h₂, h₃, h₄, hv | hv | hv⟩ |
      ⟨V, a, b, hV, h₁, h₂, h₃, h₄, hv, hab⟩)
    · refine ⟨evenFourConcatZeroSubspace V, ?_, ?_⟩
      · rw [finrank_evenFourConcatZeroSubspace, hV]
      · exact isMSubspace_evenFourConcat_iff.mpr (Or.inl ⟨V, h₁, h₂, h₃, h₄, rfl⟩)
    · refine ⟨evenFourConcatZeroSubspace V ⊔
        Submodule.span (ZMod 2) {evenFourConcatVec a 0 1}, ?_, ?_⟩
      · rw [finrank_evenFourConcatZeroSubspace_sup_single V a (Or.inr one_ne_zero), hV]
      · exact isMSubspace_evenFourConcat_iff.mpr (Or.inr (Or.inl ⟨V, a, h₁, h₂, h₃, h₄, hv, rfl⟩))
    · refine ⟨evenFourConcatZeroSubspace V ⊔
        Submodule.span (ZMod 2) {evenFourConcatVec a 1 0}, ?_, ?_⟩
      · rw [finrank_evenFourConcatZeroSubspace_sup_single V a (Or.inl one_ne_zero), hV]
      · exact isMSubspace_evenFourConcat_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨V, a, h₁, h₂, h₃, h₄, hv, rfl⟩)))
    · refine ⟨evenFourConcatZeroSubspace V ⊔
        Submodule.span (ZMod 2) {evenFourConcatVec a 1 1}, ?_, ?_⟩
      · rw [finrank_evenFourConcatZeroSubspace_sup_single V a (Or.inl one_ne_zero), hV]
      · exact isMSubspace_evenFourConcat_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨V, a, h₁, h₂, h₃, h₄, hv, rfl⟩))))
    · refine ⟨evenFourConcatZeroSubspace V ⊔
        Submodule.span (ZMod 2) {evenFourConcatVec a 1 0, evenFourConcatVec b 0 1}, ?_, ?_⟩
      · rw [finrank_evenFourConcatZeroSubspace_sup_pair V a b, hV, hm2]
      · exact isMSubspace_evenFourConcat_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨V, a, b, h₁, h₂, h₃, h₄, hv, hab, rfl⟩))))

/-- Necessary and sufficient condition for a bent four-concatenation
$f_1 \parallel f_2 \parallel f_3 \parallel f_4$ on $\mathbb{F}_2^{2(m+1)}$ ($m \ge 1$) to lie
outside the completed Maiorana–McFarland class $\mathcal{M}^\#$. -/
theorem evenFourConcat_not_mem_mmCompletedClass_iff {m : ℕ} (hm : 1 ≤ m)
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 (evenFourConcat f₁ f₂ f₃ f₄)) :
    evenFourConcat f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) ↔
      (¬ ∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m + 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V) ∧
      (¬ ∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        ((∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₂) = 0 ∧
            firstDeriv v f₃ + firstDeriv v (translateMap a f₄) = 0) ∨
          (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
            firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0) ∨
          (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₄) = 0 ∧
            firstDeriv v f₂ + firstDeriv v (translateMap a f₃) = 0))) ∧
      (¬ ∃ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (a b : Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m - 1 ∧
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        (∀ v ∈ V, firstDeriv v f₁ + firstDeriv v (translateMap a f₃) = 0 ∧
          firstDeriv v f₂ + firstDeriv v (translateMap a f₄) = 0 ∧
          firstDeriv v f₁ + firstDeriv v (translateMap b f₂) = 0 ∧
          firstDeriv v f₃ + firstDeriv v (translateMap b f₄) = 0) ∧
        (∀ x : Fin (2 * m) → ZMod 2,
          f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0)) := by
  rw [evenFourConcat_mem_mmCompletedClass_iff hm hf, not_or, not_or]

/-! ### Criterion for $g \parallel h \parallel g \parallel (h + 1)$ in $\mathcal{M}^\#$ -/

private lemma firstDeriv_add_one_zmod2 {V : Type*} [AddCommGroup V]
    (v : V) (h : V → ZMod 2) :
    firstDeriv v (h + 1) = firstDeriv v h := by
  ext x
  simp only [firstDeriv_apply, Pi.add_apply, Pi.one_apply]
  calc (h (x + v) + 1) + (h x + 1)
      = (h (x + v) + h x) + ((1 : ZMod 2) + 1) := by abel
    _ = h (x + v) + h x := by rw [add_self_zmod2, add_zero]

private lemma translateMap_add_one_zmod2 {V : Type*} [AddCommGroup V]
    (a : V) (h : V → ZMod 2) :
    translateMap a (h + 1) = translateMap a h + 1 := by
  ext x; rfl

private lemma isMSubspace_add_one_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (h : V → ZMod 2) (U : Submodule (ZMod 2) V) :
    IsMSubspace (h + 1) U ↔ IsMSubspace h U := by
  simp only [isMSubspace_iff, secondDeriv_def, firstDeriv_add_one_zmod2]

private lemma firstDeriv_add_firstDeriv_translateMap_eq_secondDeriv {V : Type*}
    [AddCommGroup V] (v a : V) (φ : V → ZMod 2) :
    firstDeriv v φ + firstDeriv v (translateMap a φ) = secondDeriv v a φ := by
  ext x
  simp only [Pi.add_apply, firstDeriv_apply, translateMap_apply, secondDeriv_apply,
    add_right_comm x v a]
  abel

/-- For any two bent Boolean functions $g, h : \mathbb{F}_2^{2m} \to \mathbb{F}_2$, the canonical
four-concatenation $g \parallel h \parallel g \parallel (h + 1)$ is bent on
$\mathbb{F}_2^{2(m+1)}$. -/
theorem isBentZMod2_evenFourConcat_ghg_add_one {m : ℕ}
    {g h : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hg : IsBentZMod2 g) (hh : IsBentZMod2 h) :
    IsBentZMod2 (evenFourConcat g h g (h + 1)) := by
  have hh1 : IsBentZMod2 (h + 1) := isBentZMod2_add_one hh
  rw [isBentZMod2_evenFourConcat_iff hg hh hg hh1]
  intro ω
  rw [bentDualZMod2_add_one hh, Pi.add_apply, Pi.one_apply]
  calc
    bentDualZMod2 g ω + bentDualZMod2 h ω + bentDualZMod2 g ω + (bentDualZMod2 h ω + 1)
      = (bentDualZMod2 g ω + bentDualZMod2 g ω) +
          (bentDualZMod2 h ω + bentDualZMod2 h ω) + 1 := by abel
    _ = 1 := by rw [add_self_zmod2, add_self_zmod2, add_zero, zero_add]

/-- For bent Boolean functions $g, h : \mathbb{F}_2^{2m} \to \mathbb{F}_2$, the bent
four-concatenation $g \parallel h \parallel g \parallel (h + 1)$ belongs to the completed
Maiorana–McFarland class $\mathcal{M}^\#$ on $\mathbb{F}_2^{2(m+1)}$ if and only if $g$ and $h$
share a common $m$-dimensional $\mathcal{M}$-subspace $U \le \mathbb{F}_2^{2m}$. -/
theorem evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff {m : ℕ}
    {g h : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hg : IsBentZMod2 g) (hh : IsBentZMod2 h) :
    evenFourConcat g h g (h + 1) ∈ mmCompletedClass (m + 1) ↔
      ∃ U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) U = m ∧ IsMSubspace g U ∧ IsMSubspace h U := by
  have hf := isBentZMod2_evenFourConcat_ghg_add_one hg hh
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · intro _
      exact ⟨⊥, finrank_bot _ _, isMSubspace_bot g, isMSubspace_bot h⟩
    · intro _
      rw [dillon_mem_mmCompletedClass_iff hf]
      let w : Fin (2 * (0 + 1)) → ZMod 2 := evenFourConcatVec 0 1 0
      have hw0 : w ≠ 0 := by
        intro h0
        rw [← evenFourConcatVec_zero, evenFourConcatVec_inj] at h0
        exact one_ne_zero h0.2.1
      have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) = 1 :=
        finrank_span_singleton hw0
      exact ⟨Submodule.span (ZMod 2) {w}, hdim,
        isMSubspace_of_finrank_le_one _ _ (by rw [hdim])⟩
  · rw [evenFourConcat_mem_mmCompletedClass_iff hm hf]
    constructor
    · rintro (⟨V, hV, hVg, _, _, _⟩ |
        ⟨V, _, hV, hVg, hVh, _, _, _⟩ |
        ⟨V, a, b, hV, hVg, hVh, _, _, hvab, hab⟩)
      · have hle := finrank_le_of_isBentZMod2_of_isMSubspace hg hVg
        omega
      · exact ⟨V, hV, hVg, hVh⟩
      · have hva_g : ∀ v ∈ V, secondDeriv v a g = 0 := by
          intro v hv
          rw [← firstDeriv_add_firstDeriv_translateMap_eq_secondDeriv]
          exact (hvab v hv).1
        have hva_h : ∀ v ∈ V, secondDeriv v a h = 0 := by
          intro v hv
          have h2 := (hvab v hv).2.1
          rw [translateMap_add_one_zmod2, firstDeriv_add_one_zmod2,
            firstDeriv_add_firstDeriv_translateMap_eq_secondDeriv] at h2
          exact h2
        have ha_notMem : a ∉ V := by
          intro haV
          have h0 := congrFun (hvab a haV).2.2.1 0
          simp only [Pi.add_apply, Pi.zero_apply, firstDeriv_translateMap_apply, zero_add] at h0
          have hab0 := hab 0
          simp only [zero_add, Pi.add_apply, Pi.one_apply] at hab0
          have heq : g 0 + h b + g a + (h (a + b) + 1) =
              (firstDeriv a g 0 + firstDeriv a h b) + 1 := by
            simp only [firstDeriv_apply, zero_add, add_comm b a]
            abel
          rw [heq, h0, zero_add] at hab0
          exact one_ne_zero hab0
        refine ⟨V ⊔ Submodule.span (ZMod 2) {a}, ?_, ?_, ?_⟩
        · rw [finrank_sup_span_singleton_of_notMem V ha_notMem, hV]
          omega
        · exact isMSubspace_sup_span_singleton_iff.mpr ⟨hVg, hva_g⟩
        · exact isMSubspace_sup_span_singleton_iff.mpr ⟨hVh, hva_h⟩
    · rintro ⟨U, hU, hUg, hUh⟩
      refine Or.inr (Or.inl ⟨U, 0, hU, hUg, hUh, hUg, (isMSubspace_add_one_iff h U).mpr hUh,
        Or.inr (Or.inl fun v _ ↦ ⟨?_, ?_⟩)⟩)
      · rw [translateMap_zero, add_self_zmod2]
      · rw [translateMap_zero, firstDeriv_add_one_zmod2, add_self_zmod2]

/-- If the bent four-concatenation $g \parallel h \parallel g \parallel (h + 1)$ of bent functions
$g, h : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ belongs to $\mathcal{M}^\#$ on
$\mathbb{F}_2^{2(m+1)}$, then both $g$ and $h$ belong to $\mathcal{M}^\#$ on
$\mathbb{F}_2^{2m}$. -/
theorem mem_mmCompletedClass_of_evenFourConcat_ghg_add_one_mem {m : ℕ}
    {g h : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hg : IsBentZMod2 g) (hh : IsBentZMod2 h)
    (hf : evenFourConcat g h g (h + 1) ∈ mmCompletedClass (m + 1)) :
    g ∈ mmCompletedClass m ∧ h ∈ mmCompletedClass m := by
  obtain ⟨U, hU, hUg, hUh⟩ :=
    (evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff hg hh).mp hf
  exact ⟨(dillon_mem_mmCompletedClass_iff hg).mpr ⟨U, hU, hUg⟩,
    (dillon_mem_mmCompletedClass_iff hh).mpr ⟨U, hU, hUh⟩⟩

end Papers.arxiv_2508_14265
