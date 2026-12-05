module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeNormalReflection.NonnormalConjClasses
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Presentations, Validity, and Isomorphism Criterion for Split Metacyclic $p$-Groups

This module formalizes the group presentations $G(p, m, n, \lambda, k)$ and $G(p, m, n, k)$ of
metacyclic $p$-groups, Hempel's validity congruence criterion, the canonical isomorphism from
valid split presentations $G(p, m, n, k)$ to the semidirect product model
`SplitMetacyclicGroup (p ^ m) (p ^ n) u hu`, and the Humphries–Skabelund isomorphism criterion.

## Main declarations

* `Papers.arxiv_2512_24546.metacyclicRels`, `Papers.arxiv_2512_24546.MetacyclicPresentation`,
  `Papers.arxiv_2512_24546.splitMetacyclicRels`,
  `Papers.arxiv_2512_24546.SplitMetacyclicPresentation`: two-generator presentations
  $G(p, m, n, \lambda, k)$ and $G(p, m, n, k)$ and their generator relations.
* `Papers.arxiv_2512_24546.IsValidMetacyclicPresentation`,
  `Papers.arxiv_2512_24546.IsValidSplitPresentation`,
  `Papers.arxiv_2512_24546.isValidMetacyclicPresentation_iff`,
  `Papers.arxiv_2512_24546.isValidSplitPresentation_iff`: order-$p^{m+n}$ validity predicates and
  the congruence characterizations $k^{p^n} \equiv 1 \pmod{p^m}$ and
  $p^\lambda(k - 1) \equiv 0 \pmod{p^m}$.
* `Papers.arxiv_2512_24546.splitPresentationUnit`,
  `Papers.arxiv_2512_24546.splitPresentationMulEquiv`,
  `Papers.arxiv_2512_24546.natCard_splitMetacyclicPresentation`,
  `Papers.arxiv_2512_24546.exponent_splitMetacyclicPresentation`: canonical isomorphism
  $G(p, m, n, k) \simeq^* (\mathbb{Z}/p^m\mathbb{Z}) \rtimes (\mathbb{Z}/p^n\mathbb{Z})$ together
  with finiteness, $p$-group, metacyclicity, cardinality $p^{m+n}$, and exponent $p^{\max(m, n)}$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 1, Eq. (1.2)–(1.3) and Theorem 1.1(I):
    `splitMetacyclicRels`, `SplitMetacyclicPresentation`, `isValidSplitPresentation_iff`,
    `splitPresentationMulEquiv`. (Theorem 1.1(II) is in `IsomorphismCriterion.lean`.)
  * Section 2, Definition 2.1:
    `metacyclicRels`, `MetacyclicPresentation`, `splitMetacyclicRels`,
    `SplitMetacyclicPresentation`.
  * Section 2, Fact 2.2 (`\label{eq:well-definedness}`, citing Hempel 2000):
    `IsValidMetacyclicPresentation`, `IsValidSplitPresentation`,
    `isValidMetacyclicPresentation_iff`, `isValidSplitPresentation_iff`.
  * Section 2, Proof of Corollary 2.8 (`\label{cor:pge3-all-similar}`, Eq. (2.4)):
    `natCard_splitMetacyclicPresentation`, `exponent_splitMetacyclicPresentation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Group Presentations $G(p, m, n, \lambda, k)$ and $G(p, m, n, k)$ -/

/-- Defining relators of the general metacyclic $p$-group presentation
$G(p, m, n, \lambda, k) = \langle a, b \mid a^{p^m} = 1,\, b^{p^n} = a^{p^\lambda},\,
b a b^{-1} = a^k \rangle$. -/
def metacyclicRels (p m n lam : ℕ) (k : ℤ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (p ^ m),
   FreeGroup.of 1 ^ (p ^ n) * (FreeGroup.of 0 ^ (p ^ lam))⁻¹,
   FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹}

/-- Unfolding equation for `metacyclicRels`. -/
theorem metacyclicRels_def (p m n lam : ℕ) (k : ℤ) :
    metacyclicRels p m n lam k =
      {FreeGroup.of 0 ^ (p ^ m),
       FreeGroup.of 1 ^ (p ^ n) * (FreeGroup.of 0 ^ (p ^ lam))⁻¹,
       FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹} := rfl

/-- General metacyclic $p$-group presentation $G(p, m, n, \lambda, k)$. -/
abbrev MetacyclicPresentation (p m n lam : ℕ) (k : ℤ) : Type :=
  PresentedGroup (metacyclicRels p m n lam k)

/-- First generator $a$ of `MetacyclicPresentation p m n lam k`. -/
def metacyclicGenA (p m n lam : ℕ) (k : ℤ) : MetacyclicPresentation p m n lam k :=
  PresentedGroup.of 0

/-- Second generator $b$ of `MetacyclicPresentation p m n lam k`. -/
def metacyclicGenB (p m n lam : ℕ) (k : ℤ) : MetacyclicPresentation p m n lam k :=
  PresentedGroup.of 1

/-- Power relation $a^{p^m} = 1$ in `MetacyclicPresentation p m n lam k`. -/
theorem metacyclicGenA_pow (p m n lam : ℕ) (k : ℤ) :
    (metacyclicGenA p m n lam k) ^ (p ^ m) = 1 := by
  have hmem : FreeGroup.of 0 ^ (p ^ m) ∈ metacyclicRels p m n lam k := by
    simp [metacyclicRels_def]
  have hmk : PresentedGroup.mk (rels := metacyclicRels p m n lam k)
      (FreeGroup.of 0 ^ (p ^ m)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [metacyclicGenA, PresentedGroup.of] using hmk

/-- Extension relation $b^{p^n} = a^{p^\lambda}$ in `MetacyclicPresentation p m n lam k`. -/
theorem metacyclicGenB_pow (p m n lam : ℕ) (k : ℤ) :
    (metacyclicGenB p m n lam k) ^ (p ^ n) = (metacyclicGenA p m n lam k) ^ (p ^ lam) := by
  have hmem : FreeGroup.of 1 ^ (p ^ n) * (FreeGroup.of 0 ^ (p ^ lam))⁻¹ ∈
      metacyclicRels p m n lam k := by
    simp [metacyclicRels_def]
  have hmk : PresentedGroup.mk (rels := metacyclicRels p m n lam k)
      (FreeGroup.of 1 ^ (p ^ n) * (FreeGroup.of 0 ^ (p ^ lam))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  rw [map_mul, map_pow, map_inv, map_pow] at hmk
  exact mul_inv_eq_one.mp hmk

/-- Conjugation relation $b a b^{-1} = a^k$ in `MetacyclicPresentation p m n lam k`. -/
theorem conj_metacyclicGenB_genA (p m n lam : ℕ) (k : ℤ) :
    metacyclicGenB p m n lam k * metacyclicGenA p m n lam k * (metacyclicGenB p m n lam k)⁻¹ =
      (metacyclicGenA p m n lam k) ^ k := by
  have hmem : FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹ ∈
      metacyclicRels p m n lam k := by
    simp [metacyclicRels_def]
  have hmk : PresentedGroup.mk (rels := metacyclicRels p m n lam k)
      (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv, map_zpow] at hmk
  exact mul_inv_eq_one.mp hmk

/-- Defining relators of the split metacyclic $p$-group presentation
$G(p, m, n, k) = \langle a, b \mid a^{p^m} = b^{p^n} = 1,\, b a b^{-1} = a^k \rangle$. -/
def splitMetacyclicRels (p m n : ℕ) (k : ℤ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (p ^ m),
   FreeGroup.of 1 ^ (p ^ n),
   FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹}

/-- Unfolding equation for `splitMetacyclicRels`. -/
theorem splitMetacyclicRels_def (p m n : ℕ) (k : ℤ) :
    splitMetacyclicRels p m n k =
      {FreeGroup.of 0 ^ (p ^ m),
       FreeGroup.of 1 ^ (p ^ n),
       FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹} := rfl

/-- Split metacyclic $p$-group presentation $G(p, m, n, k)$. -/
abbrev SplitMetacyclicPresentation (p m n : ℕ) (k : ℤ) : Type :=
  PresentedGroup (splitMetacyclicRels p m n k)

/-- First generator $a$ of `SplitMetacyclicPresentation p m n k`. -/
def genA (p m n : ℕ) (k : ℤ) : SplitMetacyclicPresentation p m n k :=
  PresentedGroup.of 0

/-- Second generator $b$ of `SplitMetacyclicPresentation p m n k`. -/
def genB (p m n : ℕ) (k : ℤ) : SplitMetacyclicPresentation p m n k :=
  PresentedGroup.of 1

/-- Power relation $a^{p^m} = 1$ in `SplitMetacyclicPresentation p m n k`. -/
theorem genA_pow (p m n : ℕ) (k : ℤ) : (genA p m n k) ^ (p ^ m) = 1 := by
  have hmem : FreeGroup.of 0 ^ (p ^ m) ∈ splitMetacyclicRels p m n k := by
    simp [splitMetacyclicRels_def]
  have hmk : PresentedGroup.mk (rels := splitMetacyclicRels p m n k)
      (FreeGroup.of 0 ^ (p ^ m)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [genA, PresentedGroup.of] using hmk

/-- Power relation $b^{p^n} = 1$ in `SplitMetacyclicPresentation p m n k`. -/
theorem genB_pow (p m n : ℕ) (k : ℤ) : (genB p m n k) ^ (p ^ n) = 1 := by
  have hmem : FreeGroup.of 1 ^ (p ^ n) ∈ splitMetacyclicRels p m n k := by
    simp [splitMetacyclicRels_def]
  have hmk : PresentedGroup.mk (rels := splitMetacyclicRels p m n k)
      (FreeGroup.of 1 ^ (p ^ n)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [genB, PresentedGroup.of] using hmk

/-- Conjugation relation $b a b^{-1} = a^k$ in `SplitMetacyclicPresentation p m n k`. -/
theorem conj_genB_genA (p m n : ℕ) (k : ℤ) :
    genB p m n k * genA p m n k * (genB p m n k)⁻¹ = (genA p m n k) ^ k := by
  have hmem : FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹ ∈
      splitMetacyclicRels p m n k := by
    simp [splitMetacyclicRels_def]
  have hmk : PresentedGroup.mk (rels := splitMetacyclicRels p m n k)
      (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ k)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv, map_zpow] at hmk
  exact mul_inv_eq_one.mp hmk

/-! ### 2. Validity Criterion (Hempel's Fact and Theorem 1.1(I)) -/

/-- Validity predicate for $G(p, m, n, \lambda, k)$: the presented group has order $p^{m+n}$. -/
def IsValidMetacyclicPresentation (p m n lam : ℕ) (k : ℤ) : Prop :=
  Nat.card (MetacyclicPresentation p m n lam k) = p ^ (m + n)

/-- Unfolding equation for `IsValidMetacyclicPresentation`. -/
theorem isValidMetacyclicPresentation_def (p m n lam : ℕ) (k : ℤ) :
    IsValidMetacyclicPresentation p m n lam k ↔
      Nat.card (MetacyclicPresentation p m n lam k) = p ^ (m + n) := Iff.rfl

/-- Validity predicate for $G(p, m, n, k)$: the presented group has order $p^{m+n}$. -/
def IsValidSplitPresentation (p m n : ℕ) (k : ℤ) : Prop :=
  Nat.card (SplitMetacyclicPresentation p m n k) = p ^ (m + n)

/-- Unfolding equation for `IsValidSplitPresentation`. -/
theorem isValidSplitPresentation_def (p m n : ℕ) (k : ℤ) :
    IsValidSplitPresentation p m n k ↔
      Nat.card (SplitMetacyclicPresentation p m n k) = p ^ (m + n) := Iff.rfl

private lemma closure_presentedGroup_fin2 (rels : Set (FreeGroup (Fin 2))) :
    Subgroup.closure ({PresentedGroup.of (rels := rels) 0,
      PresentedGroup.of (rels := rels) 1} : Set (PresentedGroup rels)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  refine FreeGroup.induction_on w (Subgroup.one_mem _) (fun i ↦ ?_)
    (fun _ h ↦ Subgroup.inv_mem _ h) (fun _ _ hx hy ↦ Subgroup.mul_mem _ hx hy)
  fin_cases i
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)

private lemma finite_zpowers_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ^ m = 1) : Finite (Subgroup.zpowers x) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine Finite.of_surjective (fun i : Fin m ↦ ⟨x ^ (i : ℕ), ⟨(i : ℤ), zpow_natCast x i⟩⟩) ?_
  rintro ⟨y, z, rfl⟩
  have hz : x ^ z = x ^ (z.natMod m) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z m, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow,
      mul_one]
    have hnonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (NeZero.ne m))
    rw [← Int.toNat_of_nonneg hnonneg, zpow_natCast]
    rfl
  have hlt : z.natMod m < m := Int.natMod_lt (NeZero.ne m)
  exact ⟨⟨z.natMod m, hlt⟩, Subtype.ext hz.symm⟩

private lemma metacyclicPresentation_base_normal {p m n lam : ℕ} (hp : p.Prime) (k : ℤ) :
    (Subgroup.zpowers (metacyclicGenA p m n lam k)).Normal := by
  let φ : MetacyclicPresentation p m n lam k →* MetacyclicPresentation p m n lam k :=
    (MulAut.conj (metacyclicGenB p m n lam k)).toMonoidHom
  have hfin_H : Finite (Subgroup.zpowers (metacyclicGenA p m n lam k)) :=
    finite_zpowers_of_pow_eq_one (pow_pos hp.pos m) (metacyclicGenA_pow p m n lam k)
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← closure_presentedGroup_fin2,
    Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  · have hmap_le : (Subgroup.zpowers (metacyclicGenA p m n lam k)).map φ ≤
        Subgroup.zpowers (metacyclicGenA p m n lam k) := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
      change metacyclicGenB p m n lam k * metacyclicGenA p m n lam k *
        (metacyclicGenB p m n lam k)⁻¹ ∈ Subgroup.zpowers (metacyclicGenA p m n lam k)
      rw [conj_metacyclicGenB_genA]
      exact Subgroup.zpow_mem_zpowers (metacyclicGenA p m n lam k) k
    have hcard_map : Nat.card ((Subgroup.zpowers (metacyclicGenA p m n lam k)).map φ) =
        Nat.card (Subgroup.zpowers (metacyclicGenA p m n lam k)) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ φ
        (MulAut.conj (metacyclicGenB p m n lam k)).injective).symm.toEquiv
    have hmap_eq : (Subgroup.zpowers (metacyclicGenA p m n lam k)).map φ =
        Subgroup.zpowers (metacyclicGenA p m n lam k) :=
      Subgroup.eq_of_le_of_card_ge hmap_le hcard_map.ge
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have hmem : φ h ∈ (Subgroup.zpowers (metacyclicGenA p m n lam k)).map φ :=
        Subgroup.mem_map_of_mem φ hh
      rwa [hmap_eq] at hmem
    · intro hbh
      change φ h ∈ Subgroup.zpowers (metacyclicGenA p m n lam k) at hbh
      rw [← hmap_eq, Subgroup.mem_map] at hbh
      rcases hbh with ⟨h', hh', heq⟩
      have hinj : h' = h := (MulAut.conj (metacyclicGenB p m n lam k)).injective heq
      rwa [← hinj]

private lemma metacyclicPresentation_quot_zpowers {p m n lam : ℕ} (hp : p.Prime) (k : ℤ) :
    have : (Subgroup.zpowers (metacyclicGenA p m n lam k)).Normal :=
      metacyclicPresentation_base_normal hp k
    Subgroup.zpowers (QuotientGroup.mk
      (s := Subgroup.zpowers (metacyclicGenA p m n lam k)) (metacyclicGenB p m n lam k)) = ⊤ := by
  have : (Subgroup.zpowers (metacyclicGenA p m n lam k)).Normal :=
    metacyclicPresentation_base_normal hp k
  let G := MetacyclicPresentation p m n lam k
  let a := metacyclicGenA p m n lam k
  let b := metacyclicGenB p m n lam k
  let H : Subgroup G := Subgroup.zpowers a
  let qB : G ⧸ H := QuotientGroup.mk b
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by
    change g ∈ Subgroup.closure {PresentedGroup.of 0, PresentedGroup.of 1}
    rw [closure_presentedGroup_fin2]
    trivial
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (Subgroup.one_mem _)
    (fun _ _ _ _ h1 h2 ↦ Subgroup.mul_mem _ h1 h2)
    (fun _ _ h1 ↦ Subgroup.inv_mem _ h1) hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have haH : QuotientGroup.mk (s := H) a = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers a)
    change QuotientGroup.mk (s := H) a ∈ Subgroup.zpowers qB
    rw [haH]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers qB

private lemma finite_and_natCard_le_metacyclicPresentation {p m n lam : ℕ} (hp : p.Prime)
    (k : ℤ) :
    Finite (MetacyclicPresentation p m n lam k) ∧
      Nat.card (MetacyclicPresentation p m n lam k) ≤ p ^ (m + n) := by
  let G := MetacyclicPresentation p m n lam k
  let a := metacyclicGenA p m n lam k
  let b := metacyclicGenB p m n lam k
  let H : Subgroup G := Subgroup.zpowers a
  have ha_pow : a ^ (p ^ m) = 1 := metacyclicGenA_pow p m n lam k
  have hfin_H : Finite H := finite_zpowers_of_pow_eq_one (pow_pos hp.pos m) ha_pow
  have : H.Normal := metacyclicPresentation_base_normal hp k
  let qB : G ⧸ H := QuotientGroup.mk b
  have hquot_zpowers : Subgroup.zpowers qB = ⊤ := metacyclicPresentation_quot_zpowers hp k
  have hqB_pow : qB ^ (p ^ n) = 1 := by
    change (QuotientGroup.mk (s := H) b) ^ (p ^ n) = 1
    rw [← QuotientGroup.mk_pow, metacyclicGenB_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.zpow_mem_zpowers a (p ^ lam : ℕ)
  have hfin_quot : Finite (G ⧸ H) := by
    have hfin_zp : Finite (Subgroup.zpowers qB) :=
      finite_zpowers_of_pow_eq_one (pow_pos hp.pos n) hqB_pow
    rw [hquot_zpowers] at hfin_zp
    exact Finite.of_equiv (⊤ : Subgroup (G ⧸ H)) (Subgroup.topEquiv).toEquiv
  have hfin_G : Finite G :=
    (Nat.card_pos_iff.mp (by
      rw [← Subgroup.card_mul_index H, Subgroup.index_eq_card]
      exact mul_pos (Nat.card_pos_iff.mpr ⟨inferInstance, hfin_H⟩)
        (Nat.card_pos_iff.mpr ⟨inferInstance, hfin_quot⟩))).2
  refine ⟨hfin_G, ?_⟩
  have hH_le : Nat.card H ≤ p ^ m := by
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (pow_pos hp.pos m) ha_pow
  have hquot_le : H.index ≤ p ^ n := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (Subgroup.topEquiv).toEquiv, ← hquot_zpowers,
      Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (pow_pos hp.pos n) hqB_pow
  rw [← Subgroup.card_mul_index H, pow_add]
  exact Nat.mul_le_mul hH_le hquot_le

@[ext]
private structure MetacyclicExt (M N lam : ℕ) (k : ℤ) where
  x : ZMod M
  y : ZMod N

private def metacyclicCocycle (p M N lam : ℕ) (y₁ y₂ : ZMod N) : ZMod M :=
  (((y₁.val + y₂.val) / N : ℕ) : ZMod M) * (p : ZMod M) ^ lam

private lemma carry_div_add {N : ℕ} (hN : 0 < N) (a c : ℕ) :
    a / N + (a % N + c) / N = (a + c) / N := by
  apply Nat.eq_of_mul_eq_mul_left hN
  have h1 : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have h2 : N * ((a % N + c) / N) + (a % N + c) % N = a % N + c :=
    Nat.div_add_mod (a % N + c) N
  have h3 : N * ((a + c) / N) + (a + c) % N = a + c := Nat.div_add_mod (a + c) N
  have hmod : (a % N + c) % N = (a + c) % N := Nat.mod_add_mod a N c
  linarith

private lemma metacyclicCocycle_assoc {p M N lam : ℕ} [NeZero N] (y₁ y₂ y₃ : ZMod N) :
    metacyclicCocycle p M N lam y₁ y₂ + metacyclicCocycle p M N lam (y₁ + y₂) y₃ =
      metacyclicCocycle p M N lam y₂ y₃ + metacyclicCocycle p M N lam y₁ (y₂ + y₃) := by
  have hN : 0 < N := NeZero.pos N
  have hL : (y₁.val + y₂.val) / N + ((y₁ + y₂).val + y₃.val) / N =
      (y₁.val + y₂.val + y₃.val) / N := by
    rw [ZMod.val_add]
    exact carry_div_add hN (y₁.val + y₂.val) y₃.val
  have hR : (y₂.val + y₃.val) / N + (y₁.val + (y₂ + y₃).val) / N =
      (y₁.val + y₂.val + y₃.val) / N := by
    rw [ZMod.val_add, add_comm y₁.val _, carry_div_add hN (y₂.val + y₃.val) y₁.val]
    congr 1; ring
  have hcarry : (((y₁.val + y₂.val) / N + ((y₁ + y₂).val + y₃.val) / N : ℕ) : ZMod M) =
      (((y₂.val + y₃.val) / N + (y₁.val + (y₂ + y₃).val) / N : ℕ) : ZMod M) := by
    rw [hL, hR]
  simp only [metacyclicCocycle]
  push_cast at hcarry
  linear_combination (p : ZMod M) ^ lam * hcarry

private def metacyclicExtMul (p M N lam : ℕ) (k : ℤ) (g₁ g₂ : MetacyclicExt M N lam k) :
    MetacyclicExt M N lam k :=
  ⟨g₁.x + (k : ZMod M) ^ g₁.y.val * g₂.x + metacyclicCocycle p M N lam g₁.y g₂.y, g₁.y + g₂.y⟩

private def metacyclicExtOne (M N lam : ℕ) (k : ℤ) : MetacyclicExt M N lam k := ⟨0, 0⟩

private def metacyclicExtInv (p M N lam : ℕ) (k : ℤ) (g : MetacyclicExt M N lam k) :
    MetacyclicExt M N lam k :=
  ⟨-((k : ZMod M) ^ (-g.y).val * g.x + metacyclicCocycle p M N lam (-g.y) g.y), -g.y⟩

@[instance_reducible]
private def metacyclicExtGroup {p M N lam : ℕ} [NeZero N] {k : ℤ}
    (hk1 : (k : ZMod M) ^ N = 1)
    (hk2 : (p : ZMod M) ^ lam * ((k : ZMod M) - 1) = 0) :
    Group (MetacyclicExt M N lam k) :=
  let u : ZMod M := (k : ZMod M)
  have hu_pow_mod : ∀ t : ℕ, u ^ (t % N) = u ^ t := fun t ↦ by
    conv_rhs => rw [← Nat.div_add_mod t N, pow_add, pow_mul, hk1, one_pow, one_mul]
  have hu_plam : ∀ t : ℕ, u ^ t * (p : ZMod M) ^ lam = (p : ZMod M) ^ lam := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : u * (p : ZMod M) ^ lam = (p : ZMod M) ^ lam := by linear_combination hk2
      rw [pow_succ', mul_assoc, ih, h1]
  { mul := metacyclicExtMul p M N lam k
    one := metacyclicExtOne M N lam k
    inv := metacyclicExtInv p M N lam k
    mul_assoc := fun g₁ g₂ g₃ ↦ by
      ext
      · change (metacyclicExtMul p M N lam k (metacyclicExtMul p M N lam k g₁ g₂) g₃).x =
          (metacyclicExtMul p M N lam k g₁ (metacyclicExtMul p M N lam k g₂ g₃)).x
        dsimp only [metacyclicExtMul]
        have hpow : (k : ZMod M) ^ (g₁.y + g₂.y).val =
            (k : ZMod M) ^ g₁.y.val * (k : ZMod M) ^ g₂.y.val := by
          rw [ZMod.val_add, hu_pow_mod, pow_add]
        have hcoc : (k : ZMod M) ^ g₁.y.val * metacyclicCocycle p M N lam g₂.y g₃.y =
            metacyclicCocycle p M N lam g₂.y g₃.y := by
          simp only [metacyclicCocycle]
          calc (k : ZMod M) ^ g₁.y.val *
                  ((((g₂.y.val + g₃.y.val) / N : ℕ) : ZMod M) * (p : ZMod M) ^ lam)
              = (((g₂.y.val + g₃.y.val) / N : ℕ) : ZMod M) *
                  (u ^ g₁.y.val * (p : ZMod M) ^ lam) := by dsimp only [u]; ring
            _ = (((g₂.y.val + g₃.y.val) / N : ℕ) : ZMod M) * (p : ZMod M) ^ lam := by
                  rw [hu_plam]
        have hassoc := metacyclicCocycle_assoc (p := p) (M := M) (lam := lam) g₁.y g₂.y g₃.y
        rw [hpow]
        linear_combination -hcoc + hassoc
      · exact add_assoc g₁.y g₂.y g₃.y
    one_mul := fun g ↦ by
      ext
      · change (metacyclicExtMul p M N lam k (metacyclicExtOne M N lam k) g).x = g.x
        simp [metacyclicExtMul, metacyclicExtOne, metacyclicCocycle,
          Nat.div_eq_of_lt (ZMod.val_lt g.y)]
      · exact zero_add g.y
    mul_one := fun g ↦ by
      ext
      · change (metacyclicExtMul p M N lam k g (metacyclicExtOne M N lam k)).x = g.x
        simp [metacyclicExtMul, metacyclicExtOne, metacyclicCocycle,
          Nat.div_eq_of_lt (ZMod.val_lt g.y)]
      · exact add_zero g.y
    inv_mul_cancel := fun g ↦ by
      ext
      · change (metacyclicExtMul p M N lam k (metacyclicExtInv p M N lam k g) g).x =
          (metacyclicExtOne M N lam k).x
        dsimp only [metacyclicExtMul, metacyclicExtOne, metacyclicExtInv]
        ring
      · exact neg_add_cancel g.y }

private def exists_surjective_metacyclicExt {p m n lam : ℕ} (hp : p.Prime) (_hm : 1 ≤ m)
    (hn : 1 ≤ n) {k : ℤ}
    (hk1 : (k : ZMod (p ^ m)) ^ (p ^ n) = 1)
    (hk2 : (p : ZMod (p ^ m)) ^ lam * ((k : ZMod (p ^ m)) - 1) = 0) :
    Σ' _ : Group (MetacyclicExt (p ^ m) (p ^ n) lam k),
      {φ : MetacyclicPresentation p m n lam k →* MetacyclicExt (p ^ m) (p ^ n) lam k //
        Function.Surjective φ} := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let M := p ^ m
  let N := p ^ n
  have hN_ge : 2 ≤ N := by
    have : 2 ≤ p := hp.two_le
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      _ ≤ p ^ n := Nat.pow_le_pow_left this n
  let instGrp : Group (MetacyclicExt M N lam k) := metacyclicExtGroup hk1 hk2
  let A : MetacyclicExt M N lam k := ⟨1, 0⟩
  let B : MetacyclicExt M N lam k := ⟨0, 1⟩
  have h1_val : (1 : ZMod N).val = 1 := by
    have h := ZMod.val_natCast_of_lt (n := N) (a := 1) (by omega)
    simpa using h
  have hA_pow : ∀ t : ℕ, A ^ t = ⟨(t : ZMod M), 0⟩ := fun t ↦ by
    induction t with
    | zero => rw [pow_zero]; simp only [Nat.cast_zero]; rfl
    | succ t ih =>
      rw [pow_succ', ih]
      ext
      · change (metacyclicExtMul p M N lam k A ⟨(t : ZMod M), 0⟩).x = ((t + 1 : ℕ) : ZMod M)
        simp only [A, metacyclicExtMul, metacyclicCocycle, ZMod.val_zero, add_zero, Nat.zero_div,
          Nat.cast_zero, zero_mul, pow_zero, one_mul, Nat.cast_add, Nat.cast_one]
        exact add_comm 1 (t : ZMod M)
      · change (metacyclicExtMul p M N lam k A ⟨(t : ZMod M), 0⟩).y = 0
        exact add_zero 0
  have hA_zpow : ∀ z : ℤ, A ^ z = ⟨(z : ZMod M), 0⟩ := fun z ↦ by
    cases z with
    | ofNat t =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, hA_pow]; simp
    | negSucc t =>
      rw [zpow_negSucc, hA_pow]
      apply inv_eq_of_mul_eq_one_left
      ext
      · change (metacyclicExtMul p M N lam k ⟨((Int.negSucc t : ℤ) : ZMod M), 0⟩
            ⟨(((t + 1 : ℕ) : ZMod M)), 0⟩).x =
          (metacyclicExtOne M N lam k).x
        simp only [metacyclicExtMul, metacyclicExtOne, metacyclicCocycle, ZMod.val_zero,
          add_zero, Nat.zero_div, Nat.cast_zero, zero_mul, pow_zero, one_mul]
        push_cast; ring
      · exact add_zero 0
  have hB_pow_lt : ∀ t : ℕ, t < N → B ^ t = ⟨0, (t : ZMod N)⟩ := by
    intro t ht
    induction t with
    | zero => rw [pow_zero]; simp only [Nat.cast_zero]; rfl
    | succ t ih =>
      rw [pow_succ', ih (by omega)]
      ext
      · change (metacyclicExtMul p M N lam k B ⟨0, (t : ZMod N)⟩).x = 0
        dsimp only [B, metacyclicExtMul, metacyclicCocycle]
        have ht_val : ((t : ZMod N)).val = t := ZMod.val_natCast_of_lt (by omega)
        have hdiv : ((1 : ZMod N).val + ((t : ZMod N)).val) / N = 0 :=
          Nat.div_eq_of_lt (by omega)
        rw [hdiv, Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero]
      · change (metacyclicExtMul p M N lam k B ⟨0, (t : ZMod N)⟩).y = ((t + 1 : ℕ) : ZMod N)
        dsimp only [B, metacyclicExtMul]
        push_cast; ring
  have hB_pow_N : B ^ N = ⟨(p : ZMod M) ^ lam, 0⟩ := by
    have hN_eq : N = (N - 1) + 1 := by omega
    have hN_pow : B ^ ((N - 1) + 1) = ⟨(p : ZMod M) ^ lam, 0⟩ := by
      rw [pow_succ', hB_pow_lt (N - 1) (by omega)]
      ext
      · change (metacyclicExtMul p M N lam k B ⟨0, ((N - 1 : ℕ) : ZMod N)⟩).x =
          (p : ZMod M) ^ lam
        dsimp only [B, metacyclicExtMul, metacyclicCocycle]
        have ht_val : (((N - 1 : ℕ) : ZMod N)).val = N - 1 :=
          ZMod.val_natCast_of_lt (by omega)
        have hdiv : ((1 : ZMod N).val + (((N - 1 : ℕ) : ZMod N)).val) / N = 1 := by
          rw [h1_val, ht_val, Nat.add_sub_cancel' (by omega), Nat.div_self (NeZero.pos N)]
        rw [hdiv, Nat.cast_one, one_mul, mul_zero, add_zero, zero_add]
      · change (metacyclicExtMul p M N lam k B ⟨0, ((N - 1 : ℕ) : ZMod N)⟩).y = 0
        dsimp only [B, metacyclicExtMul]
        have hN_cast : ((1 : ZMod N) + ((N - 1 : ℕ) : ZMod N)) = (N : ZMod N) := by
          have : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := Nat.cast_one.symm
          rw [this, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
        rw [hN_cast, ZMod.natCast_self]
    rwa [← hN_eq] at hN_pow
  let φ : MetacyclicPresentation p m n lam k →* MetacyclicExt M N lam k :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then A else B) (by
      intro r hr
      simp only [metacyclicRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
        rw [hA_pow, ZMod.natCast_self]; rfl
      · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h),
          hB_pow_N, hA_pow, Nat.cast_pow, mul_inv_cancel]
      · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h), mul_inv_eq_one]
        ext
        · change (metacyclicExtMul p M N lam k (metacyclicExtMul p M N lam k B A)
              (metacyclicExtInv p M N lam k B)).x = (A ^ k).x
          rw [hA_zpow]
          dsimp only [A, B, metacyclicExtMul, metacyclicExtInv, metacyclicCocycle]
          have hk_plam : (k : ZMod M) * (p : ZMod M) ^ lam = (p : ZMod M) ^ lam := by
            linear_combination hk2
          simp only [ZMod.val_zero, add_zero, h1_val, Nat.div_eq_of_lt (by omega : 1 < N),
            Nat.cast_zero, zero_mul, pow_one, mul_one, zero_add, mul_zero]
          have hcomm : (((1 + (-1 : ZMod N).val) / N : ℕ) : ZMod M) =
              ((((-1 : ZMod N).val + 1) / N : ℕ) : ZMod M) := by
            rw [add_comm]
          rw [hcomm]
          linear_combination -((((-1 : ZMod N).val + 1) / N : ℕ) : ZMod M) * hk_plam
        · change (metacyclicExtMul p M N lam k (metacyclicExtMul p M N lam k B A)
              (metacyclicExtInv p M N lam k B)).y = (A ^ k).y
          rw [hA_zpow]
          dsimp only [A, B, metacyclicExtMul, metacyclicExtInv]
          ring)
  have hφ_surj : Function.Surjective φ := by
    intro ⟨x, y⟩
    refine ⟨metacyclicGenA p m n lam k ^ x.val * metacyclicGenB p m n lam k ^ y.val, ?_⟩
    have hφA : φ (metacyclicGenA p m n lam k) = A := by
      change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) = A
      simp only [PresentedGroup.toGroup.of, ↓reduceIte]
    have hφB : φ (metacyclicGenB p m n lam k) = B := by
      change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = B
      simp only [PresentedGroup.toGroup.of]
      exact ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h)
    rw [map_mul, map_pow, map_pow, hφA, hφB, hA_pow, hB_pow_lt y.val (ZMod.val_lt y),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ext
    · change (metacyclicExtMul p M N lam k ⟨x, 0⟩ ⟨0, y⟩).x = x
      simp [metacyclicExtMul, metacyclicCocycle, Nat.div_eq_of_lt (ZMod.val_lt y)]
    · change (metacyclicExtMul p M N lam k ⟨x, 0⟩ ⟨0, y⟩).y = y
      exact zero_add y
  exact ⟨inferInstance, ⟨φ, hφ_surj⟩⟩

/-- **Hempel's validity criterion** (`arXiv:2512.24546`, Section 2, Fact 2.2, citing Hempel 2000):
for a prime $p$ and integers $m, n \ge 1$, the presentation $G(p, m, n, \lambda, k)$ defines a
group of order $p^{m+n}$ if and only if $k^{p^n} \equiv 1 \pmod{p^m}$ and
$p^\lambda(k - 1) \equiv 0 \pmod{p^m}$. -/
theorem isValidMetacyclicPresentation_iff {p m n lam : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (k : ℤ) :
    IsValidMetacyclicPresentation p m n lam k ↔
      (k : ZMod (p ^ m)) ^ (p ^ n) = 1 ∧
        (p : ZMod (p ^ m)) ^ lam * ((k : ZMod (p ^ m)) - 1) = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  constructor
  · intro hcard
    let G := MetacyclicPresentation p m n lam k
    let a := metacyclicGenA p m n lam k
    let b := metacyclicGenB p m n lam k
    let H : Subgroup G := Subgroup.zpowers a
    have ha_pow : a ^ (p ^ m) = 1 := metacyclicGenA_pow p m n lam k
    have : H.Normal := metacyclicPresentation_base_normal hp k
    let qB : G ⧸ H := QuotientGroup.mk b
    have hquot_zpowers : Subgroup.zpowers qB = ⊤ := metacyclicPresentation_quot_zpowers hp k
    have hqB_pow : qB ^ (p ^ n) = 1 := by
      change (QuotientGroup.mk (s := H) b) ^ (p ^ n) = 1
      rw [← QuotientGroup.mk_pow, metacyclicGenB_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.zpow_mem_zpowers a (p ^ lam : ℕ)
    have hH_le : Nat.card H ≤ p ^ m := by
      rw [Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one (pow_pos hp.pos m) ha_pow
    have hquot_le : H.index ≤ p ^ n := by
      rw [Subgroup.index_eq_card, ← Nat.card_congr (Subgroup.topEquiv).toEquiv, ← hquot_zpowers,
        Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one (pow_pos hp.pos n) hqB_pow
    have hmul_eq : Nat.card H * H.index = p ^ m * p ^ n := by
      rw [Subgroup.card_mul_index H, ← pow_add]
      exact hcard
    have hH_eq : Nat.card H = p ^ m := by
      have hpos_m : 0 < p ^ m := pow_pos hp.pos m
      have hpos_n : 0 < p ^ n := pow_pos hp.pos n
      nlinarith
    have hord_a : orderOf a = p ^ m := by
      rw [← Nat.card_zpowers]
      exact hH_eq
    have hconj_pow : ∀ t : ℕ, b ^ t * a * (b ^ t)⁻¹ = a ^ (k ^ t) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hre : b ^ (t + 1) * a * (b ^ (t + 1))⁻¹ = b * (b ^ t * a * (b ^ t)⁻¹) * b⁻¹ := by
          rw [pow_succ']; group
        rw [hre, ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply, conj_metacyclicGenB_genA,
          ← zpow_mul, pow_succ']
    have hconj_ab : b * a * b⁻¹ = a ^ k := conj_metacyclicGenB_genA p m n lam k
    have hb_pow_ab : b ^ (p ^ n) = a ^ (p ^ lam) := metacyclicGenB_pow p m n lam k
    constructor
    · have h1 : a ^ (k ^ (p ^ n)) = a ^ (1 : ℤ) := by
        rw [← hconj_pow (p ^ n), hb_pow_ab, zpow_one]
        group
      have h2 : a ^ (k ^ (p ^ n) - 1) = 1 := by
        rw [zpow_sub, h1, zpow_one, mul_inv_cancel]
      have hdvd : ((p ^ m : ℕ) : ℤ) ∣ k ^ (p ^ n) - 1 := by
        simpa [hord_a] using orderOf_dvd_iff_zpow_eq_one.mpr h2
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k ^ (p ^ n) - 1) (p ^ m)).mpr hdvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    · have h1 : b * a ^ (p ^ lam) * b⁻¹ = a ^ ((p ^ lam : ℤ) * k) := by
        have hc : b * a ^ (p ^ lam) * b⁻¹ = (b * a * b⁻¹) ^ (p ^ lam) := by simp
        rw [hc, hconj_ab, ← zpow_natCast, ← zpow_mul, mul_comm]
        push_cast; rfl
      have h2 : b * a ^ (p ^ lam) * b⁻¹ = a ^ (p ^ lam : ℤ) := by
        rw [← hb_pow_ab, ← pow_succ', pow_succ, mul_inv_cancel_right]
        norm_cast
      have h3 : a ^ ((p ^ lam : ℤ) * (k - 1)) = 1 := by
        have heq : (p ^ lam : ℤ) * (k - 1) = (p ^ lam : ℤ) * k - (p ^ lam : ℤ) := by ring
        rw [heq, zpow_sub, ← h1, h2, mul_inv_cancel]
      have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (p ^ lam : ℤ) * (k - 1) := by
        simpa [hord_a] using orderOf_dvd_iff_zpow_eq_one.mpr h3
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p ^ lam : ℤ) * (k - 1)) (p ^ m)).mpr hdvd
      push_cast at h0
      exact h0
  · rintro ⟨hk1, hk2⟩
    let M := p ^ m
    let N := p ^ n
    obtain ⟨_, ⟨φ, hφ_surj⟩⟩ := exists_surjective_metacyclicExt hp hm hn hk1 hk2
    obtain ⟨hfin_G, hcard_le⟩ := finite_and_natCard_le_metacyclicPresentation (lam := lam) hp k
    have hcard_ext : Nat.card (MetacyclicExt M N lam k) = p ^ (m + n) := by
      rw [Nat.card_congr ⟨fun g ↦ (g.x, g.y), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]
    have hcard_ge : p ^ (m + n) ≤ Nat.card (MetacyclicPresentation p m n lam k) := by
      rw [← hcard_ext]
      let _ : Finite (MetacyclicPresentation p m n lam k) := hfin_G
      let _ := Fintype.ofFinite (MetacyclicPresentation p m n lam k)
      let _ : Fintype (MetacyclicExt M N lam k) :=
        Fintype.ofEquiv (ZMod M × ZMod N)
          ⟨fun p ↦ ⟨p.1, p.2⟩, fun g ↦ (g.x, g.y), fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective φ hφ_surj
    exact le_antisymm hcard_le hcard_ge

/-- An endomorphism of `PresentedGroup rels` fixing every canonical generator
`PresentedGroup.of i` is the identity map. -/
theorem presentedGroup_hom_eq_id {α : Type*} {rels : Set (FreeGroup α)}
    (φ : PresentedGroup rels →* PresentedGroup rels)
    (h : ∀ i : α, φ (PresentedGroup.of i) = PresentedGroup.of i) (x : PresentedGroup rels) :
    φ x = x := by
  let mk : FreeGroup α →* PresentedGroup rels :=
    QuotientGroup.mk' (Subgroup.normalClosure rels)
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  change φ (mk w) = mk w
  refine FreeGroup.induction_on w (by rw [map_one, map_one]) (fun i ↦ h i)
    (fun _ ih ↦ by rw [map_inv, map_inv, ih])
    (fun _ _ ih1 ih2 ↦ by rw [map_mul, map_mul, ih1, ih2])

/-- **Theorem 1.1(I) / Fact 2.2** (`arXiv:2512.24546`, Eq. (1.3) and Eq. (2.1)): for a prime $p$ and
integers $m, n \ge 1$, the split metacyclic presentation $G(p, m, n, k)$ has order $p^{m+n}$ if and
only if $k^{p^n} \equiv 1 \pmod{p^m}$. -/
theorem isValidSplitPresentation_iff {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℤ) :
    IsValidSplitPresentation p m n k ↔ (k : ZMod (p ^ m)) ^ (p ^ n) = 1 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let f : SplitMetacyclicPresentation p m n k →* MetacyclicPresentation p m n m k :=
    PresentedGroup.toGroup (f := fun i ↦ PresentedGroup.of i) (by
      intro r hr
      simp only [splitMetacyclicRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of]
        exact metacyclicGenA_pow p m n m k
      · simp only [map_pow, FreeGroup.lift_apply_of]
        have hB : metacyclicGenB p m n m k ^ (p ^ n) = metacyclicGenA p m n m k ^ (p ^ m) :=
          metacyclicGenB_pow p m n m k
        rw [metacyclicGenA_pow] at hB
        exact hB
      · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
        exact mul_inv_eq_one.mpr (conj_metacyclicGenB_genA p m n m k))
  let g : MetacyclicPresentation p m n m k →* SplitMetacyclicPresentation p m n k :=
    PresentedGroup.toGroup (f := fun i ↦ PresentedGroup.of i) (by
      intro r hr
      simp only [metacyclicRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of]
        exact genA_pow p m n k
      · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
        change genB p m n k ^ (p ^ n) * (genA p m n k ^ (p ^ m))⁻¹ = 1
        rw [genA_pow, genB_pow, inv_one, mul_one]
      · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
        exact mul_inv_eq_one.mpr (conj_genB_genA p m n k))
  have heq : SplitMetacyclicPresentation p m n k ≃* MetacyclicPresentation p m n m k :=
    { toFun := f
      invFun := g
      left_inv := presentedGroup_hom_eq_id (g.comp f) fun i ↦ by
        fin_cases i
        · simp only [MonoidHom.coe_comp, Function.comp_apply, f, g, PresentedGroup.toGroup.of]
        · simp only [MonoidHom.coe_comp, Function.comp_apply, f, g, PresentedGroup.toGroup.of]
      right_inv := presentedGroup_hom_eq_id (f.comp g) fun i ↦ by
        fin_cases i
        · simp only [MonoidHom.coe_comp, Function.comp_apply, f, g, PresentedGroup.toGroup.of]
        · simp only [MonoidHom.coe_comp, Function.comp_apply, f, g, PresentedGroup.toGroup.of]
      map_mul' := f.map_mul }
  rw [isValidSplitPresentation_def, Nat.card_congr heq.toEquiv, ← isValidMetacyclicPresentation_def,
    isValidMetacyclicPresentation_iff hp hm hn]
  have hpm : (p : ZMod (p ^ m)) ^ m = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [hpm]

/-! ### 3. Canonical Isomorphism to `SplitMetacyclicGroup` and Structural Invariants -/

/-- The unit $u \in (\mathbb{Z}/p^m\mathbb{Z})^\times$ determined by an integer $k$ satisfying
$k^{p^n} \equiv 1 \pmod{p^m}$ for a prime $p$ and $n \ge 1$. -/
def splitPresentationUnit {p m n : ℕ} (hp : p.Prime) (_hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) : (ZMod (p ^ m))ˣ where
  val := (k : ZMod (p ^ m))
  inv := (k : ZMod (p ^ m)) ^ (p ^ n - 1)
  val_inv := by
    have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    rw [← pow_succ', Nat.sub_add_cancel hpos, hk]
  inv_val := by
    have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    rw [← pow_succ, Nat.sub_add_cancel hpos, hk]

/-- Underlying ring value of `splitPresentationUnit`. -/
@[simp, grind =]
theorem val_splitPresentationUnit {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    ((splitPresentationUnit hp hn hk : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) := rfl

/-- The unit `splitPresentationUnit hp hn hk` has $p^n$-th power equal to $1$. -/
theorem splitPresentationUnit_pow {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    (splitPresentationUnit hp hn hk) ^ (p ^ n) = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, val_splitPresentationUnit, Units.val_one, hk]

/-- Universal homomorphism out of `SplitMetacyclicGroup m d u hu` (for $d \neq 0$): given
$a, b \in G$ with $a^m = 1$, $b^d = 1$, and $b a b^{-1} = a^{\tilde{u}}$, sending
$(1, 0) \mapsto a$ and $(0, 1) \mapsto b$. -/
def splitMetacyclicLiftHom {G : Type*} [Group G] {m d : ℕ} (hd : d ≠ 0) {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) {a b : G} (ha : a ^ m = 1) (hb : b ^ d = 1)
    (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ)) :
    SplitMetacyclicGroup m d u hu →* G :=
  have : NeZero d := ⟨hd⟩
  let φa : Multiplicative (ZMod m) →* G :=
    (ZMod.lift m ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by
      simpa using congrArg Additive.ofMul ha⟩).toMultiplicativeLeft
  let φb : Multiplicative (ZMod d) →* G :=
    (ZMod.lift d ⟨zmultiplesHom (Additive G) (Additive.ofMul b), by
      simpa using congrArg Additive.ofMul hb⟩).toMultiplicativeLeft
  have hφa_int : ∀ z : ℤ, φa (Multiplicative.ofAdd (z : ZMod m)) = a ^ z := fun z ↦ by
    let p : {f : ℤ →+ Additive G // f (m : ℤ) = 0} :=
      ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by simpa using congrArg Additive.ofMul ha⟩
    simpa only [φa, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
      zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
      congrArg Additive.toMul (ZMod.lift_coe m p z)
  have hφb_int : ∀ z : ℤ, φb (Multiplicative.ofAdd (z : ZMod d)) = b ^ z := fun z ↦ by
    let p : {f : ℤ →+ Additive G // f (d : ℤ) = 0} :=
      ⟨zmultiplesHom (Additive G) (Additive.ofMul b), by simpa using congrArg Additive.ofMul hb⟩
    simpa only [φb, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
      zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
      congrArg Additive.toMul (ZMod.lift_coe d p z)
  have hzpow_mod : ∀ z₁ z₂ : ℤ, (z₁ : ZMod m) = (z₂ : ZMod m) → a ^ z₁ = a ^ z₂ := fun z₁ z₂ h ↦ by
    have hdvd : (m : ℤ) ∣ z₁ - z₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have heq : z₁ = z₂ + (m : ℤ) * q := by linarith
    rw [heq, zpow_add, zpow_mul, zpow_natCast, ha, one_zpow, mul_one]
  have hconj_pow : ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ =
      a ^ (ZMod.cast (((u ^ k : (ZMod m)ˣ) : ZMod m)) : ℤ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one]
      have h1 := hzpow_mod 1 (ZMod.cast (1 : ZMod m) : ℤ) (by simp)
      rwa [zpow_one] at h1
    | succ k ih =>
      have hre : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by
        rw [pow_succ']; group
      rw [hre, ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply, hconj, ← zpow_mul]
      exact hzpow_mod _ _ (by push_cast; simp [pow_succ'])
  SemidirectProduct.lift φa φb fun y ↦ by
    refine MonoidHom.ext fun x ↦ ?_
    change φa (SplitMetacyclicGroup.action m d u hu y x) = φb y * φa x * (φb y)⁻¹
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have hy : y = Multiplicative.ofAdd (j : ZMod d) := by rw [hj, ofAdd_toAdd]
    have hx : x = Multiplicative.ofAdd (z : ZMod m) := by rw [hz, ofAdd_toAdd]
    rw [hy, hx, SplitMetacyclicGroup.action_ofAdd_intCast, hφb_int, hφa_int]
    have hpow_z : ∀ k : ℕ, b ^ k * a ^ z * (b ^ k)⁻¹ =
        φa (Multiplicative.ofAdd ((((u ^ k : (ZMod m)ˣ) : ZMod m)) * (z : ZMod m))) := fun k ↦ by
      have hc : b ^ k * a ^ z * (b ^ k)⁻¹ = (b ^ k * a * (b ^ k)⁻¹) ^ z := by
        simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj (b ^ k)) a z
      rw [hc, hconj_pow k, ← zpow_mul, ← hφa_int]
      congr 1; apply Multiplicative.toAdd.injective; simp
    have hbd_int : ∀ r : ℤ, b ^ ((d : ℤ) * r) = 1 := fun r ↦ by
      rw [zpow_mul, zpow_natCast, hb, one_zpow]
    have hud_int : ∀ r : ℤ, u ^ ((d : ℤ) * r) = 1 := fun r ↦ by
      rw [zpow_mul, zpow_natCast, hu, one_zpow]
    cases j with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, hpow_z k]
    | negSucc n =>
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      let k : ℕ := (n + 1) * d - (n + 1)
      have hjeq : (Int.negSucc n : ℤ) = (k : ℤ) + (d : ℤ) * (-(n + 1 : ℤ)) := by
        have hle : n + 1 ≤ (n + 1) * d := Nat.le_mul_of_pos_right (n + 1) hd_pos
        dsimp only [k]
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        change -((n + 1 : ℕ) : ℤ) = _
        push_cast; ring
      rw [hjeq, zpow_add, zpow_add, hbd_int, hud_int, mul_one, mul_one, zpow_natCast,
        zpow_natCast, hpow_z k]

/-- Evaluation of `splitMetacyclicLiftHom` on the normal-subgroup generator $a$. -/
@[simp, grind =]
theorem splitMetacyclicLiftHom_a {G : Type*} [Group G] {m d : ℕ} (hd : d ≠ 0) {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) {a b : G} (ha : a ^ m = 1) (hb : b ^ d = 1)
    (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ)) :
    splitMetacyclicLiftHom hd hu ha hb hconj (SplitMetacyclicGroup.a m d u hu) = a := by
  have : NeZero d := ⟨hd⟩
  rw [SplitMetacyclicGroup.a_def]
  dsimp only [splitMetacyclicLiftHom]
  rw [SemidirectProduct.lift_inl, AddMonoidHom.coe_toMultiplicativeLeft]
  dsimp only [Function.comp_apply]
  rw [toAdd_ofAdd, ← Int.cast_one]
  have h := congrArg Additive.toMul
    (ZMod.lift_coe m ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by
      simpa using congrArg Additive.ofMul ha⟩ 1)
  simp only [zmultiplesHom_apply, one_zsmul, toMul_ofMul] at h
  exact h

/-- Evaluation of `splitMetacyclicLiftHom` on the complement generator $s$. -/
@[simp, grind =]
theorem splitMetacyclicLiftHom_s {G : Type*} [Group G] {m d : ℕ} (hd : d ≠ 0) {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) {a b : G} (ha : a ^ m = 1) (hb : b ^ d = 1)
    (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ)) :
    splitMetacyclicLiftHom hd hu ha hb hconj (SplitMetacyclicGroup.s m d u hu) = b := by
  have : NeZero d := ⟨hd⟩
  rw [SplitMetacyclicGroup.s_def]
  dsimp only [splitMetacyclicLiftHom]
  rw [SemidirectProduct.lift_inr, AddMonoidHom.coe_toMultiplicativeLeft]
  dsimp only [Function.comp_apply]
  rw [toAdd_ofAdd, ← Int.cast_one]
  have h := congrArg Additive.toMul
    (ZMod.lift_coe d ⟨zmultiplesHom (Additive G) (Additive.ofMul b), by
      simpa using congrArg Additive.ofMul hb⟩ 1)
  simp only [zmultiplesHom_apply, one_zsmul, toMul_ofMul] at h
  exact h

/-- Canonical group isomorphism
$G(p, m, n, k) \simeq^* (\mathbb{Z}/p^m\mathbb{Z}) \rtimes_{\sigma_u} (\mathbb{Z}/p^n\mathbb{Z})$
sending $a \mapsto (1, 0)$ and $b \mapsto (0, 1)$. -/
def splitPresentationMulEquiv {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    SplitMetacyclicPresentation p m n k ≃*
      SplitMetacyclicGroup (p ^ m) (p ^ n) (splitPresentationUnit hp hn hk)
        (splitPresentationUnit_pow hp hn hk) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let u := splitPresentationUnit hp hn hk
  let hu := splitPresentationUnit_pow hp hn hk
  let M := p ^ m
  let N := p ^ n
  let aM := SplitMetacyclicGroup.a M N u hu
  let sN := SplitMetacyclicGroup.s M N u hu
  let toHom : SplitMetacyclicPresentation p m n k →* SplitMetacyclicGroup M N u hu :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then aM else sN) (by
      intro r hr
      simp only [splitMetacyclicRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
        change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod M))) ^ M = 1
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
          map_one]
      · simp only [map_pow, FreeGroup.lift_apply_of]
        rw [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h)]
        change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod N))) ^ N = 1
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero,
          map_one]
      · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h), mul_inv_eq_one]
        have hconj := SplitMetacyclicGroup.conj_s_inl M N u hu 1
        rw [mul_one, val_splitPresentationUnit] at hconj
        change SplitMetacyclicGroup.s M N u hu *
            SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod M)) *
            (SplitMetacyclicGroup.s M N u hu)⁻¹ =
          (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod M))) ^ k
        rw [hconj, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one])
  have hconj_pres : genB p m n k * genA p m n k * (genB p m n k)⁻¹ =
      (genA p m n k) ^ (ZMod.cast (u : ZMod M) : ℤ) := by
    rw [conj_genB_genA]
    have hdvd : (M : ℤ) ∣ k - (ZMod.cast (u : ZMod M) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [val_splitPresentationUnit, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have heq : k = (ZMod.cast (u : ZMod M) : ℤ) + (M : ℤ) * q := by linarith
    rw [heq, zpow_add, zpow_mul, zpow_natCast, genA_pow, one_zpow, mul_one]
  let invHom : SplitMetacyclicGroup M N u hu →* SplitMetacyclicPresentation p m n k :=
    splitMetacyclicLiftHom (pow_ne_zero n hp.ne_zero) hu (genA_pow p m n k)
      (genB_pow p m n k) hconj_pres
  have hto_a : toHom (genA p m n k) = aM := by
    change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) = aM
    simp only [PresentedGroup.toGroup.of, ↓reduceIte]
  have hto_b : toHom (genB p m n k) = sN := by
    change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = sN
    simp only [PresentedGroup.toGroup.of]
    exact ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h)
  have hinv_a : invHom aM = genA p m n k :=
    splitMetacyclicLiftHom_a (pow_ne_zero n hp.ne_zero) hu (genA_pow p m n k)
      (genB_pow p m n k) hconj_pres
  have hinv_s : invHom sN = genB p m n k :=
    splitMetacyclicLiftHom_s (pow_ne_zero n hp.ne_zero) hu (genA_pow p m n k)
      (genB_pow p m n k) hconj_pres
  exact
    { toFun := toHom
      invFun := invHom
      left_inv := presentedGroup_hom_eq_id (invHom.comp toHom) fun i ↦ by
        fin_cases i
        · exact (congrArg invHom hto_a).trans hinv_a
        · exact (congrArg invHom hto_b).trans hinv_s
      right_inv := fun g ↦ by
        rw [← SemidirectProduct.inl_left_mul_inr_right g, map_mul, map_mul]
        congr 1
        · obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.left)
          have hgl : g.left = (Multiplicative.ofAdd (1 : ZMod M)) ^ z := by
            rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, hz, ofAdd_toAdd]
          have h1 : toHom (invHom (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod M)))) =
              SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod M)) :=
            (congrArg toHom hinv_a).trans hto_a
          rw [hgl, map_zpow, map_zpow, map_zpow, h1]
        · obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.right)
          have hgr : g.right = (Multiplicative.ofAdd (1 : ZMod N)) ^ z := by
            rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, hz, ofAdd_toAdd]
          have h2 : toHom (invHom (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod N)))) =
              SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod N)) :=
            (congrArg toHom hinv_s).trans hto_b
          rw [hgr, map_zpow, map_zpow, map_zpow, h2]
      map_mul' := toHom.map_mul }

/-- Evaluation of `splitPresentationMulEquiv` on the first generator $a$. -/
@[simp, grind =]
theorem splitPresentationMulEquiv_genA {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    splitPresentationMulEquiv hp hn hk (genA p m n k) =
      SplitMetacyclicGroup.a (p ^ m) (p ^ n) (splitPresentationUnit hp hn hk)
        (splitPresentationUnit_pow hp hn hk) := by
  dsimp only [splitPresentationMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) =
    SplitMetacyclicGroup.a (p ^ m) (p ^ n) (splitPresentationUnit hp hn hk)
      (splitPresentationUnit_pow hp hn hk)
  simp only [PresentedGroup.toGroup.of, ↓reduceIte]

/-- Evaluation of `splitPresentationMulEquiv` on the second generator $b$. -/
@[simp, grind =]
theorem splitPresentationMulEquiv_genB {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    splitPresentationMulEquiv hp hn hk (genB p m n k) =
      SplitMetacyclicGroup.s (p ^ m) (p ^ n) (splitPresentationUnit hp hn hk)
        (splitPresentationUnit_pow hp hn hk) := by
  dsimp only [splitPresentationMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) =
    SplitMetacyclicGroup.s (p ^ m) (p ^ n) (splitPresentationUnit hp hn hk)
      (splitPresentationUnit_pow hp hn hk)
  simp only [PresentedGroup.toGroup.of]
  exact ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h)

/-- Every valid split metacyclic presentation $G(p, m, n, k)$ is finite. -/
theorem finite_splitMetacyclicPresentation {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    Finite (SplitMetacyclicPresentation p m n k) := by
  have hfin : Finite (SplitMetacyclicGroup (p ^ m) (p ^ n) (splitPresentationUnit hp hn hk)
      (splitPresentationUnit_pow hp hn hk)) :=
    Nat.finite_of_card_ne_zero (by
      rw [SplitMetacyclicGroup.nat_card, ← pow_add]
      exact pow_ne_zero _ hp.ne_zero)
  exact Finite.of_equiv _ (splitPresentationMulEquiv hp hn hk).symm.toEquiv

/-- Every valid split metacyclic presentation $G(p, m, n, k)$ has order $p^{m+n}$. -/
theorem natCard_splitMetacyclicPresentation {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    Nat.card (SplitMetacyclicPresentation p m n k) = p ^ (m + n) := by
  rw [Nat.card_congr (splitPresentationMulEquiv hp hn hk).toEquiv,
    SplitMetacyclicGroup.nat_card, ← pow_add]

/-- Every valid split metacyclic presentation $G(p, m, n, k)$ is a $p$-group. -/
theorem isPGroup_splitMetacyclicPresentation {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    IsPGroup p (SplitMetacyclicPresentation p m n k) :=
  IsPGroup.of_card (natCard_splitMetacyclicPresentation hp hn hk)

/-- Every valid split metacyclic presentation $G(p, m, n, k)$ is metacyclic. -/
theorem isMetacyclic_splitMetacyclicPresentation {p m n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {k : ℤ}
    (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    Group.IsMetacyclic (SplitMetacyclicPresentation p m n k) :=
  (splitPresentationMulEquiv hp hn hk).isMetacyclic_iff.mpr inferInstance

private lemma geom_sum_mul_eq_range_mul (w : ℤ) (a b : ℕ) :
    ∑ i ∈ Finset.range (b * a), w ^ i =
      (∑ i ∈ Finset.range a, w ^ i) * ∑ j ∈ Finset.range b, (w ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_comm a b, pow_add, mul_comm]

private lemma prime_pow_dvd_geom_sum {p : ℕ} (_hp : p.Prime) {w : ℤ} (hw : (p : ℤ) ∣ w - 1)
    (e : ℕ) : (p : ℤ) ^ e ∣ ∑ i ∈ Finset.range (p ^ e), w ^ i := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hsplit : ∑ i ∈ Finset.range (p ^ (e + 1)), w ^ i =
        (∑ i ∈ Finset.range (p ^ e), w ^ i) *
          (∑ j ∈ Finset.range p, (w ^ (p ^ e)) ^ j) := by
      rw [pow_succ', geom_sum_mul_eq_range_mul]
    have hz_mod : w ^ (p ^ e) ≡ 1 [ZMOD p] := by
      have hw_mod : w ≡ 1 [ZMOD p] := (Int.modEq_iff_dvd.mpr hw).symm
      simpa using hw_mod.pow (p ^ e)
    have hsum_mod : (∑ j ∈ Finset.range p, (w ^ (p ^ e)) ^ j) ≡ 0 [ZMOD p] := by
      have hsum_eq : ∀ m : ℕ, (∑ j ∈ Finset.range m, (w ^ (p ^ e)) ^ j) ≡
          ∑ _j ∈ Finset.range m, (1 : ℤ) [ZMOD p] := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact ihm.add (by simpa using hz_mod.pow m)
      calc ∑ j ∈ Finset.range p, (w ^ (p ^ e)) ^ j
          ≡ ∑ _j ∈ Finset.range p, (1 : ℤ) [ZMOD p] := hsum_eq p
        _ = (p : ℤ) := by simp
        _ ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have hp_dvd : (p : ℤ) ∣ ∑ j ∈ Finset.range p, (w ^ (p ^ e)) ^ j :=
      Int.modEq_zero_iff_dvd.mp hsum_mod
    rw [hsplit, pow_succ]
    exact mul_dvd_mul ih hp_dvd

private lemma zmod_prime_pow_geom_sum_eq_zero {p m n e : ℕ} (hp : p.Prime) (hme : m ≤ e)
    {w : ZMod (p ^ m)} (hw : w ^ (p ^ n) = 1) :
    ∑ i ∈ Finset.range (p ^ e), w ^ i = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact Subsingleton.elim _ _
  · have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    let π := ZMod.castHom (dvd_pow_self p hm0) (ZMod p)
    have hπw : π w = 1 := by
      have h1 : (π w) ^ (p ^ n) = 1 := by rw [← map_pow, hw, map_one]
      have hfermat : ∀ r : ℕ, (π w) ^ (p ^ r) = π w := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rwa [hfermat n] at h1
    have hdvd_p : (p : ℤ) ∣ (ZMod.cast w : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hcast : ((ZMod.cast w : ℤ) : ZMod p) = π w := by
        rw [← map_intCast π, ZMod.intCast_zmod_cast]
      rw [hcast, hπw, sub_self]
    have hdvd_pe := prime_pow_dvd_geom_sum hp hdvd_p e
    have hdvd_pm : (p : ℤ) ^ m ∣ ∑ i ∈ Finset.range (p ^ e), (ZMod.cast w : ℤ) ^ i :=
      dvd_trans (pow_dvd_pow (p : ℤ) hme) hdvd_pe
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (∑ i ∈ Finset.range (p ^ e), (ZMod.cast w : ℤ) ^ i) (p ^ m)).mpr
      (by exact_mod_cast hdvd_pm)
    push_cast at h0
    simpa only [ZMod.intCast_zmod_cast] using h0

/-- Exponent of a valid split metacyclic presentation $G(p, m, n, k)$:
$\exp(G(p, m, n, k)) = p^{\max(m, n)}$ (`arXiv:2512.24546`, Eq. (2.4)). -/
theorem exponent_splitMetacyclicPresentation {p m n : ℕ} (hp : p.Prime) (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    {k : ℤ} (hk : (k : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    Monoid.exponent (SplitMetacyclicPresentation p m n k) = p ^ max m n := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let u := splitPresentationUnit hp (by omega) hk
  let hu := splitPresentationUnit_pow hp (by omega) hk
  let G := SplitMetacyclicGroup (p ^ m) (p ^ n) u hu
  let e := splitPresentationMulEquiv hp (by omega) hk
  have hexp_eq : Monoid.exponent (SplitMetacyclicPresentation p m n k) = Monoid.exponent G := by
    apply Nat.dvd_antisymm
    · apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x
      apply e.injective
      rw [map_pow, map_one, Monoid.pow_exponent_eq_one]
    · apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro g
      apply e.symm.injective
      rw [map_pow, map_one, Monoid.pow_exponent_eq_one]
  rw [hexp_eq]
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro g
    let x₀ : ZMod (p ^ m) := Multiplicative.toAdd g.left
    let y₀ : ZMod (p ^ n) := Multiplicative.toAdd g.right
    let w : ZMod (p ^ m) := ((u ^ (ZMod.cast y₀ : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))
    have hpow : ∀ t : ℕ,
        g ^ t = ⟨Multiplicative.ofAdd ((∑ i ∈ Finset.range t, w ^ i) * x₀),
          Multiplicative.ofAdd ((t : ZMod (p ^ n)) * y₀)⟩ := fun t ↦ by
      induction t with
      | zero =>
        ext <;> simp [x₀, y₀]
      | succ t ih =>
        rw [pow_succ', ih]
        ext
        · change Multiplicative.toAdd
            (g.left * SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu g.right
              (Multiplicative.ofAdd ((∑ i ∈ Finset.range t, w ^ i) * x₀))) = _
          rw [toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd,
            Finset.sum_range_succ']
          simp only [toAdd_ofAdd]
          change x₀ + w * ((∑ i ∈ Finset.range t, w ^ i) * x₀) =
            ((∑ k ∈ Finset.range t, w ^ (k + 1)) + w ^ 0) * x₀
          have hmul_sum : w * (∑ i ∈ Finset.range t, w ^ i) =
              ∑ k ∈ Finset.range t, w ^ (k + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_succ']
          rw [← mul_assoc, hmul_sum, pow_zero]
          ring
        · change Multiplicative.toAdd (g.right * Multiplicative.ofAdd ((t : ZMod (p ^ n)) * y₀)) = _
          rw [toAdd_mul, toAdd_ofAdd]
          change y₀ + (t : ZMod (p ^ n)) * y₀ = ((t + 1 : ℕ) : ZMod (p ^ n)) * y₀
          push_cast; ring
    have hw_pow : w ^ (p ^ n) = 1 := by
      dsimp [w]
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hu, one_zpow, Units.val_one]
    rw [hpow (p ^ max m n), zmod_prime_pow_geom_sum_eq_zero hp (le_max_left m n) hw_pow, zero_mul,
      ofAdd_zero]
    ext
    · rfl
    · change Multiplicative.ofAdd (((p ^ max m n : ℕ) : ZMod (p ^ n)) * y₀) = 1
      have hdvd : (p ^ n : ℕ) ∣ p ^ max m n := pow_dvd_pow p (le_max_right m n)
      have h0 : ((p ^ max m n : ℕ) : ZMod (p ^ n)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [h0, zero_mul, ofAdd_zero]
  · have ha_ord : orderOf (SplitMetacyclicGroup.a (p ^ m) (p ^ n) u hu) = p ^ m := by
      rw [SplitMetacyclicGroup.a_def, orderOf_injective SemidirectProduct.inl
        SemidirectProduct.inl_injective]
      change addOrderOf (1 : ZMod (p ^ m)) = p ^ m
      exact ZMod.addOrderOf_one (p ^ m)
    have hs_ord : orderOf (SplitMetacyclicGroup.s (p ^ m) (p ^ n) u hu) = p ^ n := by
      rw [SplitMetacyclicGroup.s_def, orderOf_injective SemidirectProduct.inr
        SemidirectProduct.inr_injective]
      change addOrderOf (1 : ZMod (p ^ n)) = p ^ n
      exact ZMod.addOrderOf_one (p ^ n)
    have h1 : p ^ m ∣ Monoid.exponent G := by
      calc p ^ m = orderOf (SplitMetacyclicGroup.a (p ^ m) (p ^ n) u hu) := ha_ord.symm
        _ ∣ Monoid.exponent G := Monoid.order_dvd_exponent (G := G) _
    have h2 : p ^ n ∣ Monoid.exponent G := by
      calc p ^ n = orderOf (SplitMetacyclicGroup.s (p ^ m) (p ^ n) u hu) := hs_ord.symm
        _ ∣ Monoid.exponent G := Monoid.order_dvd_exponent (G := G) _
    rcases le_total m n with hmn | hnm
    · rwa [max_eq_right hmn]
    · rwa [max_eq_left hnm]

/-- Every valid split presentation $G(p, m, n, k)$ ($p$ prime, $m, n \ge 1$) yields a finite
metacyclic $p$-group of split type isomorphic to
$(\mathbb{Z}/p^m\mathbb{Z}) \rtimes (\mathbb{Z}/p^n\mathbb{Z})$. -/
theorem isValidSplitPresentation_structure {p m n : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {k : ℤ} (hk : IsValidSplitPresentation p m n k) :
    Finite (SplitMetacyclicPresentation p m n k) ∧
    IsPGroup p (SplitMetacyclicPresentation p m n k) ∧
    Group.IsMetacyclic (SplitMetacyclicPresentation p m n k) ∧
    ∃ (u : (ZMod (p ^ m))ˣ) (hu : u ^ (p ^ n) = 1),
      Nonempty (SplitMetacyclicPresentation p m n k ≃*
        SplitMetacyclicGroup (p ^ m) (p ^ n) u hu) := by
  have hcong := (isValidSplitPresentation_iff hp hm hn k).mp hk
  exact ⟨finite_splitMetacyclicPresentation hp hn hcong,
    isPGroup_splitMetacyclicPresentation hp hn hcong,
    isMetacyclic_splitMetacyclicPresentation hp hn hcong,
    splitPresentationUnit hp hn hcong,
    splitPresentationUnit_pow hp hn hcong,
    ⟨splitPresentationMulEquiv hp hn hcong⟩⟩

/-- Unconditional non-degenerate witness for `IsValidMetacyclicPresentation`: the non-split
quaternion group $G(2, 2, 1, 1, -1) \simeq Q_8$ of order $8$. -/
theorem isValidMetacyclicPresentation_witness :
    IsValidMetacyclicPresentation 2 2 1 1 (-1) ∧
    Finite (MetacyclicPresentation 2 2 1 1 (-1)) ∧
    IsPGroup 2 (MetacyclicPresentation 2 2 1 1 (-1)) := by
  have hval : IsValidMetacyclicPresentation 2 2 1 1 (-1) :=
    (isValidMetacyclicPresentation_iff Nat.prime_two (by decide) (by decide) (-1)).mpr
      ⟨by decide, by decide⟩
  have hcard : Nat.card (MetacyclicPresentation 2 2 1 1 (-1)) = 2 ^ (2 + 1) := hval
  exact ⟨hval, Nat.finite_of_card_ne_zero (by rw [hcard]; decide), IsPGroup.of_card hcard⟩

/-- Unconditional non-degenerate witness for `IsValidSplitPresentation`: the non-abelian
split metacyclic $2$-group $G(2, 5, 3, 7)$ of order $256$. -/
theorem isValidSplitPresentation_witness :
    IsValidSplitPresentation 2 5 3 7 ∧
    Finite (SplitMetacyclicPresentation 2 5 3 7) ∧
    IsPGroup 2 (SplitMetacyclicPresentation 2 5 3 7) ∧
    Group.IsMetacyclic (SplitMetacyclicPresentation 2 5 3 7) := by
  have hcong : ((7 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by decide
  exact ⟨(isValidSplitPresentation_iff Nat.prime_two (by decide) (by decide) 7).mpr hcong,
    finite_splitMetacyclicPresentation Nat.prime_two (by decide) hcong,
    isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide) hcong,
    isMetacyclic_splitMetacyclicPresentation Nat.prime_two (by decide) hcong⟩

end Papers.arxiv_2512_24546

end
