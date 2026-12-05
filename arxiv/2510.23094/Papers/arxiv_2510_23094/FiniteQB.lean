module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Liu, Heyan Wang, Wenjuan Chen, "The
   completeness and congruences of quasi-Boolean algebras", arXiv:2510.23094,
   https://arxiv.org/abs/2510.23094. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2510_23094.Preliminaries

/-!
# Finite and Irreducible Quasi-Boolean Algebras

This module formalizes Section 3 (*Finite quasi-Boolean algebras*, lines 322–472) of Xiaohao Liu,
Heyan Wang, and Wenjuan Chen, *The completeness and congruences of quasi-Boolean algebras*
(`arXiv:2510.23094`), under standard Lean axioms.

We establish the structure of clouds and their unique regular representatives, the involutive
complementation bijection between complementary clouds, the parity and cloud decomposition of
non-flat quasi-Boolean algebras with finitely many regular elements, the theory and product
representations of irreducible quasi-Boolean algebras, and the structure and cardinality parity of
flat quasi-Boolean algebras.

## Main declarations

* `Papers.arxiv_2510_23094.existsUnique_isRegular_mem_cloud`,
  `Papers.arxiv_2510_23094.cloud_eq_cloud_sup_self`,
  `Papers.arxiv_2510_23094.cloud_eq_of_isRegular_mem`: unique regular representative of each
  cloud.
* `Papers.arxiv_2510_23094.complSet`, `Papers.arxiv_2510_23094.complSet_cloud`,
  `Papers.arxiv_2510_23094.cloudComplMap`, `Papers.arxiv_2510_23094.bijective_cloudComplMap`,
  `Papers.arxiv_2510_23094.cloudComplEquiv`: elementwise complementation $X^\ast$ and bijection
  $\mathrm{cl}(x) \simeq \mathrm{cl}(x^\ast)$.
* `Papers.arxiv_2510_23094.compl_ne_self_of_not_isFlat`,
  `Papers.arxiv_2510_23094.cloud_inter_cloud_compl_eq_empty`,
  `Papers.arxiv_2510_23094.cloud_inter_cloud_eq_empty_of_ne`,
  `Papers.arxiv_2510_23094.even_natCard_regularSubalgebra`,
  `Papers.arxiv_2510_23094.exists_cloud_partition_of_finite_regular`,
  `Papers.arxiv_2510_23094.even_card_of_not_isFlat`: fixed-point-free complementation, disjoint
  cloud decomposition, and even cardinality of finite non-flat `QB`-algebras.
* `Papers.arxiv_2510_23094.IsIrreducibleQB`, `Papers.arxiv_2510_23094.isIrreducibleQB_QB4`,
  `Papers.arxiv_2510_23094.not_isIrreducibleQB_QBA`,
  `Papers.arxiv_2510_23094.isIrreducibleQB_QB6`,
  `Papers.arxiv_2510_23094.quotChiIsoQB2OfIrreducible`: irreducible `QB`-algebras, concrete
  examples, and $\mathbf{Q}/\chi \cong \mathbf{2}$.
* `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flat_embedding`,
  `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flat_iso`,
  `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flatOdd_embedding`,
  `Papers.arxiv_2510_23094.FlatNat`, `Papers.arxiv_2510_23094.qb4_counterexample_cor3_4`,
  `Papers.arxiv_2510_23094.exists_qbIso_qb2_prod_flatOdd_iff`,
  `Papers.arxiv_2510_23094.qb6IsoQB2ProdFlatOddOne`: embedding and isomorphism characterizations
  of irreducible `QB`-algebras and counterexamples to the unrefined finite-odd-factor claims.
* `Papers.arxiv_2510_23094.inf_eq_sup_and_eq_bot_of_isFlat`,
  `Papers.arxiv_2510_23094.regularSet_eq_singleton_bot_of_isFlat`,
  `Papers.arxiv_2510_23094.cloud_bot_eq_univ_of_isFlat`,
  `Papers.arxiv_2510_23094.card_eq_even_add_card_selfCompl_of_isFlat`: structure and cardinality
  parity of flat `QB`-algebras.

## Source correspondence

* Lemma 3.1 (`\label{Lemma Cloud}`, lines 326–331) & Remark 3.1 (lines 333–335):
  `existsUnique_isRegular_mem_cloud`, `cloud_eq_cloud_sup_self`, `cloud_eq_of_isRegular_mem`.
* Lemma 3.2 (`\label{Lemma number}`, lines 338–354) & $X^\ast$ (line 356):
  `complSet`, `eq_compl_of_mem_cloud_of_compl_mem_cloud`,
  `sup_self_eq_compl_sup_self_of_mem_cloud`, `compl_mem_cloud_compl`,
  `compl_mem_cloud_of_eq_compl`.
* Lemma 3.3 (`\label{clx}`, lines 358–364) & Lemma 3.4 (`\label{bijection}`, lines 367–373):
  `complSet_cloud`, `complSet_cloud_eq`, `cloudComplMap`, `bijective_cloudComplMap`,
  `cloudComplEquiv`.
* Lemma 3.5 (`\label{neq}`, lines 375–381), Corollary 3.1 (`\label{cor empty}`, lines 383–389),
  Remark 3.2 (lines 391–393): `compl_ne_self_of_not_isFlat`, `cloud_inter_cloud_compl_eq_empty`,
  `disjoint_cloud_cloud_compl`, `cloud_inter_cloud_eq_empty_of_ne`.
* Proposition 3.1 (`\label{non flat number}`, lines 395–407): `even_natCard_regularSubalgebra`,
  `even_card_regularSubalgebra`, `exists_cloud_partition_of_finite_regular`,
  `even_card_of_not_isFlat`, `even_natCard_of_not_isFlat`.
* Definition 3.1 (`\label{Definition 4}`, lines 409–411), Example 3.1 (lines 413–415),
  Corollaries 3.2 & 3.3 (`\label{c3.3}`, lines 417–422): `IsIrreducibleQB`, `isIrreducibleQB_QB4`,
  `regularSet_QBA_eq`, `not_isIrreducibleQB_QBA`, `isIrreducibleQB_QB6`,
  `cloud_bot_union_cloud_top_eq_univ`, `disjoint_cloud_bot_cloud_top`,
  `quotChiIsoQB2OfIrreducible`.
* Proposition 3.2 (lines 425–435) & Corollary 3.4 (lines 437–440):
  `isIrreducibleQB_iff_exists_flat_embedding`, `isIrreducibleQB_iff_exists_flat_iso`,
  `exists_quotTau_iso_flatOdd_of_isIrreducibleQB`, `isIrreducibleQB_iff_exists_flatOdd_embedding`,
  `FlatNat`, `prop3_2_infinite_counterexample`, `qb4_counterexample_cor3_4`,
  `exists_qbIso_qb2_prod_flatOdd_iff`, `qb6IsoQB2ProdFlatOddOne`.
* Lemma 3.6 (`\label{Lemma 3}`, lines 444–446), Corollary 3.5 (`\label{Cor RQ}`,
  lines 448–454), Corollary 3.6 (`\label{cl0Q}`, lines 456–461), Proposition 3.3 (lines 464–471):
  `inf_eq_sup_and_eq_bot_of_isFlat`, `regularSet_eq_singleton_bot_of_isFlat`,
  `cloud_bot_eq_univ_of_isFlat`, `card_eq_even_add_card_selfCompl_of_isFlat`.

## Formalization Notes

* **Proposition 3.2 (`arXiv:2510.23094`, Section 3, lines 425–428)**: Proposition 3.2 states
  without a finiteness hypothesis on $\mathbf{Q}$ that a non-flat `QB`-algebra $\mathbf{Q}$ is
  irreducible if and only if $\mathbf{Q}$ embeds into $\mathbf{2} \times \mathbf{F}_{2k+1}$ for
  some flat `QB`-algebra $\mathbf{F}_{2k+1}$ with $k \in \mathbb{N}$. When $\mathbf{F}_{2k+1}$
  denotes the $(2k+1)$-element flat `QB`-algebra (`FlatOdd k`), an infinite irreducible
  `QB`-algebra such as $\mathbf{2} \times \mathbf{F}_{\mathbb{N}}$ (`QB2 × FlatNat`) cannot embed
  into any finite algebra $\mathbf{2} \times \mathbf{F}_{2k+1}$
  (`prop3_2_infinite_counterexample`). For general cardinality, irreducibility of a non-flat
  $\mathbf{Q}$ is equivalent to embedding into (and indeed being isomorphic to)
  $\mathbf{2} \times \mathbf{F}$ for some flat `QB`-algebra $\mathbf{F}$
  (`isIrreducibleQB_iff_exists_flat_embedding`, `isIrreducibleQB_iff_exists_flat_iso`), while for
  finite non-flat $\mathbf{Q}$ it is equivalent to embedding into
  $\mathbf{2} \times \mathbf{F}_{2k+1}$ for some $k \in \mathbb{N}$
  (`isIrreducibleQB_iff_exists_flatOdd_embedding`).
* **Corollary 3.4 (`arXiv:2510.23094`, Section 3, lines 437–440)**: Corollary 3.4 states that a
  finite non-flat `QB`-algebra $\mathbf{Q}$ is irreducible if and only if $\mathbf{Q}$ is the
  direct product $\mathbf{2} \times \mathbf{F}_{2k+1}$ (where $\mathbf{F}_{2k+1}$ is the
  $(2k+1)$-element flat `QB`-algebra of Example 2.4 with $k \in \mathbb{N}$), and concludes
  $|Q| = 4k + 2$. The four-element `QB`-algebra $\mathbf{4}$ (`QB4`, Example 2.1 / Example 3.1) is
  finite, non-flat, and irreducible, yet $|QB4| = 4 \neq 4k + 2$ and $\mathbf{4}$ is not
  isomorphic to $\mathbf{2} \times \mathbf{F}_{2k+1}$ for any $k \in \mathbb{N}$
  (`qb4_counterexample_cor3_4`): its zero cloud $\mathrm{cl}(0) = \{0, a\}$ has cardinality $2$,
  so $\mathbf{4}$ is isomorphic to $\mathbf{2} \times \mathbf{F}$ where $\mathbf{F}$ is the
  two-element flat `QB`-algebra in which both elements satisfy $x^\ast = x$. For a finite non-flat
  `QB`-algebra $\mathbf{Q}$, isomorphism to $\mathbf{2} \times \mathbf{F}_{2k+1}$ for some
  $k \in \mathbb{N}$ holds if and only if $\mathbf{Q}$ is irreducible and $|Q| = 4k + 2$
  (`exists_qbIso_qb2_prod_flatOdd_iff`), witnessed positively by
  $\mathbf{6} \cong \mathbf{2} \times \mathbf{F}_3$ (`qb6IsoQB2ProdFlatOddOne`).
-/

@[expose] public section

namespace Papers.arxiv_2510_23094

universe u

/-! ### 1. Regular representatives of clouds (Lemma 3.1 & Remark 3.1) -/

/-- Every cloud $x / \chi$ in a quasi-Boolean algebra contains a unique regular element, namely
$x \sqcup x$. -/
theorem existsUnique_isRegular_mem_cloud {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    ∃! a : Q, IsRegular a ∧ a ∈ cloud x := by
  refine ⟨x ⊔ x, ⟨isRegular_sup_self x, sup_self_mem_cloud x⟩, ?_⟩
  rintro a ⟨ha, hax⟩
  exact ((mem_cloud_iff.mp hax).trans ha.sup_eq_self).symm

/-- Every cloud $x / \chi$ coincides with the cloud $(x \sqcup x) / \chi$ of its unique regular
representative. -/
theorem cloud_eq_cloud_sup_self {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    cloud x = cloud (x ⊔ x) :=
  cloud_eq_cloud_iff.mpr (sup_idem_of_sup x x).symm

/-- Any element belonging to the cloud of `x` generates the same cloud. -/
theorem cloud_eq_of_mem {Q : Type*} [QuasiBooleanAlgebra Q] {x a : Q} (hax : a ∈ cloud x) :
    cloud x = cloud a :=
  cloud_eq_cloud_iff.mpr (mem_cloud_iff.mp hax)

/-- If `a` is the regular element in the cloud of `x`, then `cloud x = cloud a`. -/
theorem cloud_eq_of_isRegular_mem {Q : Type*} [QuasiBooleanAlgebra Q] {x a : Q}
    (ha : IsRegular a) (hax : a ∈ cloud x) : cloud x = cloud a := by
  have ha_eq : a = x ⊔ x := ((mem_cloud_iff.mp hax).trans ha.sup_eq_self).symm
  rw [ha_eq]
  exact cloud_eq_cloud_sup_self x

/-! ### 2. Elementwise complementation and bijections between clouds (Lemmas 3.2–3.4) -/

/-- The elementwise complement $X^\ast = \{x^\ast \in Q \mid x \in X\}$ of a subset `X` of `Q`. -/
def complSet {Q : Type*} [Compl Q] (X : Set Q) : Set Q := Compl.compl '' X

/-- Definitional unfolding of `complSet` as the image under `Compl.compl`. -/
theorem complSet_def {Q : Type*} [Compl Q] (X : Set Q) : complSet X = Compl.compl '' X := rfl

/-- Existential membership characterization for `complSet`. -/
theorem mem_complSet_iff_exists {Q : Type*} [Compl Q] {X : Set Q} {z : Q} :
    z ∈ complSet X ↔ ∃ x ∈ X, xᶜ = z := Iff.rfl

/-- In a quasi-Boolean algebra, `y` belongs to `complSet X` if and only if `yᶜ ∈ X`. -/
@[simp, grind =] theorem mem_complSet_iff {Q : Type*} [QuasiBooleanAlgebra Q] {X : Set Q}
    {y : Q} : y ∈ complSet X ↔ yᶜ ∈ X := by
  rw [complSet_def, Set.mem_image]
  refine ⟨?_, fun hy ↦ ⟨yᶜ, hy, QuasiBooleanAlgebra.compl_compl y⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

/-- Elementwise complementation on subsets of a quasi-Boolean algebra is involutive. -/
@[simp, grind =] theorem complSet_complSet {Q : Type*} [QuasiBooleanAlgebra Q] (X : Set Q) :
    complSet (complSet X) = X := by
  ext y
  simp

/-- If both `y` and `yᶜ` belong to `cloud x`, then `x ⊔ x = xᶜ ⊔ xᶜ`. -/
theorem sup_self_eq_compl_sup_self_of_mem_cloud {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q}
    (hy : y ∈ cloud x) (hyc : yᶜ ∈ cloud x) : x ⊔ x = xᶜ ⊔ xᶜ := by
  calc x ⊔ x = yᶜ ⊔ yᶜ := mem_cloud_iff.mp hyc
    _ = (y ⊔ y)ᶜ := (compl_sup_self_eq y).symm
    _ = (x ⊔ x)ᶜ := by rw [← mem_cloud_iff.mp hy]
    _ = xᶜ ⊔ xᶜ := compl_sup_self_eq x

/-- For a regular element `x`, if a cloud `cloud x` contains both `y` and `yᶜ`, then `x = xᶜ`. -/
theorem eq_compl_of_mem_cloud_of_compl_mem_cloud {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q}
    (hx : IsRegular x) (hy : y ∈ cloud x) (hyc : yᶜ ∈ cloud x) : x = xᶜ := by
  calc x = x ⊔ x := hx.sup_eq_self.symm
    _ = xᶜ ⊔ xᶜ := sup_self_eq_compl_sup_self_of_mem_cloud hy hyc
    _ = xᶜ := hx.compl.sup_eq_self

/-- If `y ∈ cloud x`, then `yᶜ ∈ cloud xᶜ`. -/
theorem compl_mem_cloud_compl {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q} (hy : y ∈ cloud x) :
    yᶜ ∈ cloud xᶜ := by
  rw [mem_cloud_iff] at hy ⊢
  rw [← compl_sup_self_eq x, ← compl_sup_self_eq y, hy]

/-- Equivalence between `yᶜ ∈ cloud xᶜ` and `y ∈ cloud x`. -/
@[grind =] theorem compl_mem_cloud_compl_iff {Q : Type*} [QuasiBooleanAlgebra Q]
    {x y : Q} : yᶜ ∈ cloud xᶜ ↔ y ∈ cloud x :=
  ⟨fun h ↦ by simpa using compl_mem_cloud_compl h, compl_mem_cloud_compl⟩

/-- If `x = xᶜ` and `y ∈ cloud x`, then `yᶜ ∈ cloud x`. -/
theorem compl_mem_cloud_of_eq_compl {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q}
    (hx : x = xᶜ) (hy : y ∈ cloud x) : yᶜ ∈ cloud x := by
  have hyc : yᶜ ∈ cloud xᶜ := compl_mem_cloud_compl hy
  rwa [← hx] at hyc

/-- For a regular element `x`, the elementwise complement of `cloud x` equals `cloud xᶜ`. -/
theorem complSet_cloud {Q : Type*} [QuasiBooleanAlgebra Q] {x : Q} (hx : IsRegular x) :
    complSet (cloud x) = cloud xᶜ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact compl_mem_cloud_compl hy
  · intro y hy
    have hyx : y ⊔ y = xᶜ := (mem_cloud_iff.mp hy).symm.trans hx.compl.sup_eq_self
    have hyc : yᶜ ∈ cloud x := by
      rw [mem_cloud_iff, hx.sup_eq_self, ← compl_sup_self_eq y, hyx,
        QuasiBooleanAlgebra.compl_compl]
    exact mem_complSet_iff.mpr hyc

/-- For every element `x` of a quasi-Boolean algebra, `complSet (cloud x) = cloud xᶜ`. -/
theorem complSet_cloud_eq {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) :
    complSet (cloud x) = cloud xᶜ := by
  rw [cloud_eq_cloud_sup_self x, complSet_cloud (isRegular_sup_self x), compl_sup_self_eq,
    ← cloud_eq_cloud_sup_self xᶜ]

/-- Complementation restricted to a cloud `cloud x` as a map into `cloud xᶜ`. -/
def cloudComplMap {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) (y : cloud x) : cloud xᶜ :=
  ⟨y.1ᶜ, compl_mem_cloud_compl y.2⟩

/-- Coercion of `cloudComplMap x y` to `Q` is `(y : Q)ᶜ`. -/
@[simp, grind =] theorem coe_cloudComplMap {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q)
    (y : cloud x) : (cloudComplMap x y : Q) = (y : Q)ᶜ := rfl

/-- For a regular element `x`, the map `cloudComplMap x : cloud x → cloud xᶜ` sending `y ↦ yᶜ` is
bijective. -/
theorem bijective_cloudComplMap {Q : Type*} [QuasiBooleanAlgebra Q] {x : Q} (hx : IsRegular x) :
    Function.Bijective (cloudComplMap x) := by
  refine ⟨fun y₁ y₂ h ↦ Subtype.ext (qb_compl_injective (congrArg Subtype.val h)), fun z ↦ ?_⟩
  have hz : z.1 ∈ complSet (cloud x) := by
    rw [complSet_cloud hx]
    exact z.2
  rcases mem_complSet_iff_exists.mp hz with ⟨y, hy, hyz⟩
  exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩

/-- Canonical equivalence `cloud x ≃ cloud xᶜ` induced by involutive complementation. -/
def cloudComplEquiv {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q) : cloud x ≃ cloud xᶜ where
  toFun := cloudComplMap x
  invFun z := ⟨z.1ᶜ, by simpa using compl_mem_cloud_compl z.2⟩
  left_inv y := Subtype.ext (QuasiBooleanAlgebra.compl_compl y.1)
  right_inv z := Subtype.ext (QuasiBooleanAlgebra.compl_compl z.1)

/-- Applying `cloudComplEquiv x` agrees with `cloudComplMap x`. -/
@[simp, grind =] theorem cloudComplEquiv_apply {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q)
    (y : cloud x) : cloudComplEquiv x y = cloudComplMap x y := rfl

/-- Applying `(cloudComplEquiv x).symm` acts as complementation on the underlying element of `Q`. -/
@[simp, grind =] theorem cloudComplEquiv_symm_apply {Q : Type*} [QuasiBooleanAlgebra Q] (x : Q)
    (z : cloud xᶜ) : ((cloudComplEquiv x).symm z : Q) = (z : Q)ᶜ := rfl

/-! ### 3. Non-flat quasi-Boolean algebras, disjoint clouds, and even cardinality -/

/-- In any non-flat quasi-Boolean algebra, no element equals its own complement. -/
theorem compl_ne_self_of_not_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : ¬ IsFlat Q)
    (x : Q) : xᶜ ≠ x := by
  intro hx
  apply hQ
  rw [isFlat_iff]
  calc (⊤ : Q) = x ⊔ xᶜ := (QuasiBooleanAlgebra.sup_compl x).symm
    _ = x ⊔ x := congrArg (x ⊔ ·) hx
    _ = x ⊓ x := QuasiLattice.sup_self_eq_inf_self x
    _ = x ⊓ xᶜ := congrArg (x ⊓ ·) hx.symm
    _ = ⊥ := QuasiBooleanAlgebra.inf_compl x

/-- In a non-flat quasi-Boolean algebra, `cloud x` and `cloud xᶜ` have empty intersection for
every regular element `x`. -/
theorem cloud_inter_cloud_compl_eq_empty {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : ¬ IsFlat Q)
    {x : Q} (hx : IsRegular x) : cloud x ∩ cloud xᶜ = ∅ := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hyx, hyxc⟩
  have hxxc : x = xᶜ := by
    calc x = x ⊔ x := hx.sup_eq_self.symm
      _ = y ⊔ y := mem_cloud_iff.mp hyx
      _ = xᶜ ⊔ xᶜ := (mem_cloud_iff.mp hyxc).symm
      _ = xᶜ := hx.compl.sup_eq_self
  exact compl_ne_self_of_not_isFlat hQ x hxxc.symm

/-- In a non-flat quasi-Boolean algebra, `cloud x` and `cloud xᶜ` are disjoint for every `x : Q`. -/
theorem disjoint_cloud_cloud_compl {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : ¬ IsFlat Q)
    (x : Q) : Disjoint (cloud x) (cloud xᶜ) := by
  rw [Set.disjoint_iff_inter_eq_empty, cloud_eq_cloud_sup_self x, cloud_eq_cloud_sup_self xᶜ,
    ← compl_sup_self_eq x]
  exact cloud_inter_cloud_compl_eq_empty hQ (isRegular_sup_self x)

/-- Distinct regular elements in a quasi-Boolean algebra have empty cloud intersection. -/
theorem cloud_inter_cloud_eq_empty_of_ne {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q}
    (hx : IsRegular x) (hy : IsRegular y) (hxy : x ≠ y) : cloud x ∩ cloud y = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hzx, hzy⟩
  apply hxy
  calc x = x ⊔ x := hx.sup_eq_self.symm
    _ = z ⊔ z := mem_cloud_iff.mp hzx
    _ = y ⊔ y := (mem_cloud_iff.mp hzy).symm
    _ = y := hy.sup_eq_self

/-- Distinct regular elements in a quasi-Boolean algebra have disjoint clouds. -/
theorem disjoint_cloud_of_isRegular_of_ne {Q : Type*} [QuasiBooleanAlgebra Q] {x y : Q}
    (hx : IsRegular x) (hy : IsRegular y) (hxy : x ≠ y) : Disjoint (cloud x) (cloud y) :=
  Set.disjoint_iff_inter_eq_empty.mpr (cloud_inter_cloud_eq_empty_of_ne hx hy hxy)

/-- Any fixed-point-free involution on a finite type partitions the type into `k` complementary
pairs `Fin k ⊕ Fin k`. -/
private lemma exists_half_representatives_of_involutive {α : Type*} [Finite α] (f : α → α)
    (hinv : Function.Involutive f) (hne : ∀ a : α, f a ≠ a) :
    ∃ (k : ℕ) (g : Fin k → α),
      Function.Injective g ∧
      (∀ i j, g i ≠ f (g j)) ∧
      Function.Bijective (Sum.elim g (fun i ↦ f (g i))) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S : Finset α := Finset.univ.filter fun a ↦ e a < e (f a)
  let k : ℕ := Fintype.card {a : α // a ∈ S}
  let eS : Fin k ≃ {a : α // a ∈ S} := (Fintype.equivFin {a : α // a ∈ S}).symm
  let g : Fin k → α := fun i ↦ (eS i).1
  have hg_mem (i : Fin k) : e (g i) < e (f (g i)) := (Finset.mem_filter.mp (eS i).2).2
  have hg_inj : Function.Injective g := fun i j hij ↦ eS.injective (Subtype.ext hij)
  have hg_ne_f (i j : Fin k) : g i ≠ f (g j) := by
    intro hij
    have h₁ : e (f (g j)) < e (g j) := by
      have h := hg_mem i
      rwa [hij, hinv (g j)] at h
    exact lt_asymm (hg_mem j) h₁
  refine ⟨k, g, hg_inj, hg_ne_f, ⟨?_, ?_⟩⟩
  · rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hg_inj h)
    · exact False.elim (hg_ne_f i j h)
    · exact False.elim (hg_ne_f j i h.symm)
    · exact congrArg Sum.inr (hg_inj (hinv.injective h))
  · intro a
    have ha_ne : e a ≠ e (f a) := fun h ↦ hne a (e.injective h).symm
    rcases lt_or_gt_of_ne ha_ne with hlt | hgt
    · have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
      refine ⟨.inl (eS.symm ⟨a, haS⟩), ?_⟩
      change (eS (eS.symm ⟨a, haS⟩)).1 = a
      simp
    · have hfaS : f a ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ (f a), ?_⟩
        rwa [hinv a]
      refine ⟨.inr (eS.symm ⟨f a, hfaS⟩), ?_⟩
      change f (eS (eS.symm ⟨f a, hfaS⟩)).1 = a
      simp [hinv a]

/-- If a non-flat quasi-Boolean algebra `Q` has finitely many regular elements, then
`Nat.card (RegularSubalgebra Q)` is even. -/
theorem even_natCard_regularSubalgebra {Q : Type*} [QuasiBooleanAlgebra Q]
    [Finite (RegularSubalgebra Q)] (hQ : ¬ IsFlat Q) :
    Even (Nat.card (RegularSubalgebra Q)) := by
  classical
  let _ : Fintype (RegularSubalgebra Q) := Fintype.ofFinite (RegularSubalgebra Q)
  have hne (r : RegularSubalgebra Q) : rᶜ ≠ r := fun h ↦
    compl_ne_self_of_not_isFlat hQ (r : Q) (congrArg RegularSubalgebra.val h)
  rcases exists_half_representatives_of_involutive Compl.compl compl_involutive hne with
    ⟨k, _, _, _, hbij⟩
  let eqv : Fin k ⊕ Fin k ≃ RegularSubalgebra Q := Equiv.ofBijective _ hbij
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_fin]
  exact ⟨k, rfl⟩

/-- In any finite non-flat quasi-Boolean algebra `Q`, `Fintype.card (RegularSubalgebra Q)` is
even. -/
theorem even_card_regularSubalgebra {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    [DecidableEq Q] (hQ : ¬ IsFlat Q) :
    Even (Fintype.card (RegularSubalgebra Q)) := by
  simpa [Nat.card_eq_fintype_card] using even_natCard_regularSubalgebra hQ

/-- If a non-flat quasi-Boolean algebra `Q` has finitely many regular elements, then
$\mathscr{R}(Q)$ splits into `k` regular elements $x_1, \dots, x_k$ and their complements
$x_1^\ast, \dots, x_k^\ast$, and `Q` is the pairwise disjoint union of the `2k` clouds
$\mathrm{cl}(x_i)$ and $\mathrm{cl}(x_i^\ast)$. -/
theorem exists_cloud_partition_of_finite_regular {Q : Type*} [QuasiBooleanAlgebra Q]
    [Finite (RegularSubalgebra Q)] (hQ : ¬ IsFlat Q) :
    ∃ (k : ℕ) (x : Fin k → Q),
      (∀ i, IsRegular (x i)) ∧
      Function.Injective x ∧
      (∀ i j, x i ≠ (x j)ᶜ) ∧
      regularSet Q = (⋃ i, {x i}) ∪ (⋃ i, {(x i)ᶜ}) ∧
      Pairwise (fun i j ↦ Disjoint (cloud (x i)) (cloud (x j))) ∧
      Pairwise (fun i j ↦ Disjoint (cloud (x i)ᶜ) (cloud (x j)ᶜ)) ∧
      (∀ i j, Disjoint (cloud (x i)) (cloud (x j)ᶜ)) ∧
      (⋃ i, cloud (x i)) ∪ (⋃ i, cloud (x i)ᶜ) = Set.univ := by
  have hne (r : RegularSubalgebra Q) : rᶜ ≠ r := fun h ↦
    compl_ne_self_of_not_isFlat hQ (r : Q) (congrArg RegularSubalgebra.val h)
  rcases exists_half_representatives_of_involutive Compl.compl compl_involutive hne with
    ⟨k, r, hr_inj, hr_ne_compl, hbij⟩
  let x : Fin k → Q := fun i ↦ (r i : Q)
  have hx_reg (i : Fin k) : IsRegular (x i) := (r i).property
  have hx_inj : Function.Injective x := fun i j h ↦ hr_inj (RegularSubalgebra.ext h)
  have hx_ne_compl (i j : Fin k) : x i ≠ (x j)ᶜ := fun h ↦
    hr_ne_compl i j (RegularSubalgebra.ext h)
  have hreg_eq : regularSet Q = (⋃ i, {x i}) ∪ (⋃ i, {(x i)ᶜ}) := by
    ext a
    simp only [mem_regularSet_iff, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · rcases hbij.2 ⟨a, ha⟩ with ⟨i | i, hi⟩
      · exact Or.inl ⟨i, (congrArg RegularSubalgebra.val hi).symm⟩
      · exact Or.inr ⟨i, (congrArg RegularSubalgebra.val hi).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hx_reg i
      · exact (hx_reg i).compl
  refine ⟨k, x, hx_reg, hx_inj, hx_ne_compl, hreg_eq, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_cloud_of_isRegular_of_ne (hx_reg i) (hx_reg j) (hx_inj.ne hij)
  · intro i j hij
    exact disjoint_cloud_of_isRegular_of_ne (hx_reg i).compl (hx_reg j).compl
      (qb_compl_inj_iff.not.mpr (hx_inj.ne hij))
  · intro i j
    exact disjoint_cloud_of_isRegular_of_ne (hx_reg i) (hx_reg j).compl (hx_ne_compl i j)
  · ext y
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hy_reg : y ⊔ y ∈ regularSet Q := mem_regularSet_iff.mpr (isRegular_sup_self y)
    have hy_mem : y ∈ cloud (y ⊔ y) := cloud_eq_cloud_sup_self y ▸ self_mem_cloud y
    rw [hreg_eq] at hy_reg
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at hy_reg
    rcases hy_reg with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, hi ▸ hy_mem⟩
    · exact Or.inr ⟨i, hi ▸ hy_mem⟩

/-- Every finite non-flat quasi-Boolean algebra has even cardinality (`Fintype.card`). -/
theorem even_card_of_not_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    (hQ : ¬ IsFlat Q) : Even (Fintype.card Q) := by
  rcases exists_half_representatives_of_involutive (Compl.compl : Q → Q) qb_compl_involutive
    (compl_ne_self_of_not_isFlat hQ) with ⟨k, _, _, _, hbij⟩
  let eqv : Fin k ⊕ Fin k ≃ Q := Equiv.ofBijective _ hbij
  rw [← Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_fin]
  exact ⟨k, rfl⟩

/-- Every finite non-flat quasi-Boolean algebra has even `Nat.card`. -/
theorem even_natCard_of_not_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] [Finite Q]
    (hQ : ¬ IsFlat Q) : Even (Nat.card Q) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card]
  exact even_card_of_not_isFlat hQ

/-! ### 4. Irreducible quasi-Boolean algebras (Definition 3.1, Example 3.1, Corollaries 3.2–3.3) -/

/-- A quasi-Boolean algebra `Q` is irreducible if it is non-flat and its only regular elements are
`⊥` and `⊤` ($\mathscr{R}(Q) = \{0, 1\}$). -/
def IsIrreducibleQB (Q : Type*) [QuasiBooleanAlgebra Q] : Prop :=
  ¬ IsFlat Q ∧ regularSet Q = {⊥, ⊤}

/-- Definitional unfolding of `IsIrreducibleQB`. -/
theorem isIrreducibleQB_def (Q : Type*) [QuasiBooleanAlgebra Q] :
    IsIrreducibleQB Q = (¬ IsFlat Q ∧ regularSet Q = {⊥, ⊤}) := rfl

/-- Characterization of `IsIrreducibleQB` via non-flatness and `regularSet Q = {⊥, ⊤}`. -/
@[simp, grind =] theorem isIrreducibleQB_iff (Q : Type*) [QuasiBooleanAlgebra Q] :
    IsIrreducibleQB Q ↔ ¬ IsFlat Q ∧ regularSet Q = {⊥, ⊤} := Iff.rfl

/-- An irreducible quasi-Boolean algebra is non-flat. -/
theorem IsIrreducibleQB.not_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsIrreducibleQB Q) :
    ¬ IsFlat Q := hQ.1

/-- In an irreducible quasi-Boolean algebra, `regularSet Q = {⊥, ⊤}`. -/
theorem IsIrreducibleQB.regularSet_eq {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : regularSet Q = {⊥, ⊤} := hQ.2

/-- Elementwise characterization of irreducibility: `Q` is non-flat and every regular element is
`⊥` or `⊤`. -/
theorem isIrreducibleQB_iff_forall_isRegular {Q : Type*} [QuasiBooleanAlgebra Q] :
    IsIrreducibleQB Q ↔ ¬ IsFlat Q ∧ ∀ x : Q, IsRegular x → x = ⊥ ∨ x = ⊤ := by
  rw [isIrreducibleQB_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hx' : x ∈ ({⊥, ⊤} : Set Q) := h ▸ mem_regularSet_iff.mpr hx
    simpa using hx'
  · ext x
    simp only [mem_regularSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨h x, fun hx ↦ hx.elim (fun h0 ↦ h0 ▸ isRegular_bot) (fun h1 ↦ h1 ▸ isRegular_top)⟩

/-- The regular set of the two-element Boolean algebra $\mathbf{2}$ (`QB2`) is `{⊥, ⊤}`. -/
theorem regularSet_QB2_eq : regularSet QB2 = {⊥, ⊤} := by
  ext x
  simp only [mem_regularSet_iff, isRegular_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- The two-element Boolean algebra $\mathbf{2}$ (`QB2`) is an irreducible `QB`-algebra. -/
theorem isIrreducibleQB_QB2 : IsIrreducibleQB QB2 := ⟨QB2.not_isFlat, regularSet_QB2_eq⟩

/-- The regular set of $\mathbf{4}$ (`QB4`) is `{⊥, ⊤}`. -/
theorem regularSet_QB4_eq : regularSet QB4 = {⊥, ⊤} := by
  ext x
  simp only [mem_regularSet_iff, isRegular_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- The four-element quasi-Boolean algebra $\mathbf{4}$ (`QB4`) is irreducible. -/
theorem isIrreducibleQB_QB4 : IsIrreducibleQB QB4 := ⟨QB4.not_isFlat, regularSet_QB4_eq⟩

/-- The regular set of $\mathbf{A}$ (`QBA`) is `{⊥, a, f, ⊤}`. -/
theorem regularSet_QBA_eq : regularSet QBA = {⊥, QBA.a, QBA.f, ⊤} := by
  ext x
  simp only [mem_regularSet_iff, isRegular_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- The six-element quasi-Boolean algebra $\mathbf{A}$ (`QBA`) is not irreducible because `a` and
`f` are regular elements distinct from `⊥` and `⊤`. -/
theorem not_isIrreducibleQB_QBA : ¬ IsIrreducibleQB QBA := by
  intro h
  have ha : QBA.a ∈ regularSet QBA := by
    rw [mem_regularSet_iff, isRegular_iff]
    decide
  rw [h.regularSet_eq] at ha
  rcases ha with ha | ha <;> cases ha

/-- The regular set of $\mathbf{6}$ (`QB6`) is `{⊥, ⊤}`. -/
theorem regularSet_QB6_eq : regularSet QB6 = {⊥, ⊤} := by
  ext x
  simp only [mem_regularSet_iff, isRegular_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- The six-element quasi-Boolean algebra $\mathbf{6}$ (`QB6`) is irreducible. -/
theorem isIrreducibleQB_QB6 : IsIrreducibleQB QB6 := ⟨QB6.not_isFlat, regularSet_QB6_eq⟩

/-- Every irreducible quasi-Boolean algebra `Q` is the union `cloud ⊥ ∪ cloud ⊤`. -/
theorem cloud_bot_union_cloud_top_eq_univ {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : cloud (⊥ : Q) ∪ cloud (⊤ : Q) = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_cloud_iff, bot_sup_self, QuasiBooleanAlgebra.sup_top,
    Set.mem_univ, iff_true]
  have hx : x ⊔ x ∈ regularSet Q := mem_regularSet_iff.mpr (isRegular_sup_self x)
  rw [hQ.regularSet_eq] at hx
  rcases hx with hx | hx
  · exact Or.inl hx.symm
  · exact Or.inr hx.symm

/-- In an irreducible quasi-Boolean algebra, `cloud ⊥` and `cloud ⊤` are disjoint. -/
theorem disjoint_cloud_bot_cloud_top {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : Disjoint (cloud (⊥ : Q)) (cloud (⊤ : Q)) := by
  simpa only [compl_bot_eq_top] using disjoint_cloud_cloud_compl hQ.not_isFlat (⊥ : Q)

/-- In an irreducible quasi-Boolean algebra, `cloud ⊥ ∩ cloud ⊤ = ∅`. -/
theorem cloud_bot_inter_cloud_top_eq_empty {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : cloud (⊥ : Q) ∩ cloud (⊤ : Q) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (disjoint_cloud_bot_cloud_top hQ)

/-- Every finite irreducible quasi-Boolean algebra has even cardinality. -/
theorem even_card_of_isIrreducibleQB {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    (hQ : IsIrreducibleQB Q) : Even (Fintype.card Q) :=
  even_card_of_not_isFlat hQ.not_isFlat

/-- Canonical `QB`-isomorphism $\mathscr{R}(\mathbf{Q}) \cong \mathbf{2}$ for an irreducible
quasi-Boolean algebra `Q`. -/
noncomputable def regularSubalgebraIsoQB2OfIrreducible {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : QBIso (RegularSubalgebra Q) QB2 := by
  classical
  have htop_ne_bot : (⊤ : Q) ≠ ⊥ := (not_isFlat_iff Q).mp hQ.not_isFlat
  have hmem (r : RegularSubalgebra Q) : r = ⊥ ∨ r = ⊤ := by
    have hr : (r : Q) ∈ regularSet Q := mem_regularSet_iff.mpr r.property
    rw [hQ.regularSet_eq] at hr
    rcases hr with hr | hr
    · exact Or.inl (RegularSubalgebra.ext hr)
    · exact Or.inr (RegularSubalgebra.ext hr)
  refine
    { toFun := fun r ↦ if (r : Q) = ⊥ then .zero else .one
      invFun := fun | .zero => ⊥ | .one => ⊤
      left_inv := fun r ↦ by
        rcases hmem r with rfl | rfl <;> simp [htop_ne_bot]
      right_inv := fun b ↦ by
        cases b <;> simp [htop_ne_bot]
      map_sup' := fun r₁ r₂ ↦ by
        rcases hmem r₁ with rfl | rfl <;> rcases hmem r₂ with rfl | rfl <;>
          simp only [bot_sup_eq, top_sup_eq, sup_bot_eq, RegularSubalgebra.coe_bot,
            RegularSubalgebra.coe_top, htop_ne_bot, ↓reduceIte] <;> rfl
      map_inf' := fun r₁ r₂ ↦ by
        rcases hmem r₁ with rfl | rfl <;> rcases hmem r₂ with rfl | rfl <;>
          simp only [bot_inf_eq, top_inf_eq, inf_bot_eq, RegularSubalgebra.coe_bot,
            RegularSubalgebra.coe_top, htop_ne_bot, ↓reduceIte] <;> rfl
      map_compl' := fun r ↦ by
        rcases hmem r with rfl | rfl <;>
          simp only [compl_bot, compl_top, RegularSubalgebra.coe_bot, RegularSubalgebra.coe_top,
            htop_ne_bot, ↓reduceIte] <;> rfl
      map_bot' := by
        simp only [RegularSubalgebra.coe_bot, ↓reduceIte]
        rfl }

/-- Canonical `QB`-isomorphism $\mathbf{Q}/\chi \cong \mathbf{2}$ (`QB2`) for an irreducible
quasi-Boolean algebra `Q`. -/
noncomputable def quotChiIsoQB2OfIrreducible {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : QBIso (QuotChi Q) QB2 :=
  (quotChiIsoRegular Q).trans (regularSubalgebraIsoQB2OfIrreducible hQ)

/-- Existence of a `QB`-isomorphism $\mathbf{Q}/\chi \cong \mathbf{2}$ for any irreducible
quasi-Boolean algebra `Q`. -/
theorem nonempty_quotChiIsoQB2_of_isIrreducibleQB {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsIrreducibleQB Q) : Nonempty (QBIso (QuotChi Q) QB2) :=
  ⟨quotChiIsoQB2OfIrreducible hQ⟩

/-! ### 5. Flat quasi-Boolean algebras (Lemma 3.6, Corollaries 3.5–3.6, Proposition 3.3) -/

/-- In a flat quasi-Boolean algebra, every meet equals every join and equals `⊥`. -/
theorem inf_eq_sup_and_eq_bot_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsFlat Q)
    (x y : Q) : x ⊓ y = x ⊔ y ∧ x ⊔ y = ⊥ :=
  ⟨(inf_eq_bot_of_isFlat hQ x y).trans (sup_eq_bot_of_isFlat hQ x y).symm,
   sup_eq_bot_of_isFlat hQ x y⟩

/-- In a flat quasi-Boolean algebra, the only regular element is `⊥` ($\mathscr{R}(Q) = \{0\}$). -/
theorem regularSet_eq_singleton_bot_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q]
    (hQ : IsFlat Q) : regularSet Q = {⊥} := by
  ext x
  rw [mem_regularSet_iff, Set.mem_singleton_iff, isRegular_iff]
  refine ⟨fun hx ↦ hx.symm.trans (sup_eq_bot_of_isFlat hQ x x), fun hx ↦ ?_⟩
  rw [hx, bot_sup_self]

/-- In a flat quasi-Boolean algebra, an element is regular if and only if it equals `⊥`. -/
theorem isRegular_iff_eq_bot_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsFlat Q)
    {x : Q} : IsRegular x ↔ x = ⊥ := by
  rw [← mem_regularSet_iff, regularSet_eq_singleton_bot_of_isFlat hQ, Set.mem_singleton_iff]

/-- In a flat quasi-Boolean algebra, `cloud ⊥` is the entire carrier `Set.univ`. -/
theorem cloud_bot_eq_univ_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] (hQ : IsFlat Q) :
    cloud (⊥ : Q) = Set.univ := by
  ext x
  simp only [mem_cloud_iff, bot_sup_self, Set.mem_univ, iff_true]
  exact (sup_eq_bot_of_isFlat hQ x x).symm

/-- In a finite flat quasi-Boolean algebra, there is at least one self-complementary element
(`⊥ = ⊥ᶜ`). -/
theorem one_le_card_selfCompl_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    [DecidableEq Q] (hQ : IsFlat Q) :
    1 ≤ (Finset.univ.filter fun x : Q ↦ x = xᶜ).card := by
  refine Finset.one_le_card.mpr ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊥, ?_⟩⟩
  rw [compl_bot_eq_top, ((isFlat_iff Q).mp hQ).symm]

/-- In any finite quasi-Boolean algebra `Q`, the number of non-self-complementary elements is
even, so `Fintype.card Q = m + k` for an even natural number `m` and the count `k` of
self-complementary elements. -/
theorem exists_even_add_card_selfCompl {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    [DecidableEq Q] :
    ∃ m : ℕ, Even m ∧ Fintype.card Q = m + (Finset.univ.filter fun x : Q ↦ x = xᶜ).card := by
  let T : Finset Q := Finset.univ.filter fun x : Q ↦ ¬ (x = xᶜ)
  let f : {x : Q // x ∈ T} → {x : Q // x ∈ T} := fun u ↦
    ⟨u.1ᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1ᶜ, fun h ↦
      (Finset.mem_filter.mp u.2).2 (by simpa using congrArg Compl.compl h)⟩⟩
  have hf_inv : Function.Involutive f := fun u ↦ Subtype.ext (QuasiBooleanAlgebra.compl_compl u.1)
  have hf_ne (u : {x : Q // x ∈ T}) : f u ≠ u := fun h ↦
    (Finset.mem_filter.mp u.2).2 (congrArg Subtype.val h).symm
  rcases exists_half_representatives_of_involutive f hf_inv hf_ne with ⟨r, _, _, _, hbij⟩
  let eqv : Fin r ⊕ Fin r ≃ {x : Q // x ∈ T} := Equiv.ofBijective _ hbij
  have hT_even : Even T.card := by
    have hcard : T.card = r + r := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_fin]
    exact ⟨r, hcard⟩
  refine ⟨T.card, hT_even, ?_⟩
  have hpart : (Finset.univ.filter fun x : Q ↦ x = xᶜ).card + T.card = Fintype.card Q := by
    simpa [T] using Finset.card_filter_add_card_filter_not (fun x : Q ↦ x = xᶜ) (s := Finset.univ)
  omega

/-- For any finite flat quasi-Boolean algebra `Q` with `k` self-complementary elements (`x = xᶜ`),
`1 ≤ k`, `Fintype.card Q = m + k` for some even `m : ℕ`, and if `k = 1` then `Fintype.card Q` is
odd. -/
theorem card_eq_even_add_card_selfCompl_of_isFlat {Q : Type*} [QuasiBooleanAlgebra Q]
    [Fintype Q] [DecidableEq Q] (hQ : IsFlat Q) :
    let k := (Finset.univ.filter fun x : Q ↦ x = xᶜ).card
    1 ≤ k ∧ (∃ m : ℕ, Even m ∧ Fintype.card Q = m + k) ∧ (k = 1 → Odd (Fintype.card Q)) := by
  dsimp only
  rcases exists_even_add_card_selfCompl (Q := Q) with ⟨m, ⟨r, rfl⟩, hm⟩
  refine ⟨one_le_card_selfCompl_of_isFlat hQ, ⟨r + r, ⟨r, rfl⟩, hm⟩, fun hk ↦ ?_⟩
  refine ⟨r, ?_⟩
  omega

/-! ### 6. Product embeddings, isomorphisms, and counterexamples (Prop. 3.2 & Cor. 3.4) -/

/-- For any flat quasi-Boolean algebra `F`, the direct product `QB2 × F` is non-flat. -/
theorem not_isFlat_qb2_prod {F : Type*} [QuasiBooleanAlgebra F] : ¬ IsFlat (QB2 × F) := by
  rw [not_isFlat_iff]
  intro h
  exact QB2.not_isFlat ((isFlat_iff QB2).mpr (congrArg Prod.fst h))

/-- For any flat quasi-Boolean algebra `F`, the direct product `QB2 × F` is irreducible. -/
theorem isIrreducibleQB_qb2_prod {F : Type*} [QuasiBooleanAlgebra F] (hF : IsFlat F) :
    IsIrreducibleQB (QB2 × F) := by
  refine isIrreducibleQB_iff_forall_isRegular.mpr ⟨not_isFlat_qb2_prod, ?_⟩
  rintro ⟨b, y⟩ hreg
  have hy : y = ⊥ := (isRegular_iff_eq_bot_of_isFlat hF).mp (isRegular_prod_iff.mp hreg).2
  subst hy
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl ((isFlat_iff F).mp hF).symm)

/-- Any non-flat quasi-Boolean algebra `Q` that embeds into `QB2 × F` for a flat quasi-Boolean
algebra `F` is irreducible. -/
theorem isIrreducibleQB_of_qbEmbedding_qb2_prod {Q : Type*} {F : Type*} [QuasiBooleanAlgebra Q]
    [QuasiBooleanAlgebra F] (hQ : ¬ IsFlat Q) (hF : IsFlat F) (f : QBEmbedding Q (QB2 × F)) :
    IsIrreducibleQB Q := by
  refine isIrreducibleQB_iff_forall_isRegular.mpr ⟨hQ, fun x hx ↦ ?_⟩
  have hfx : f x ∈ regularSet (QB2 × F) := mem_regularSet_iff.mpr (map_isRegular f hx)
  rw [(isIrreducibleQB_qb2_prod hF).regularSet_eq] at hfx
  rcases hfx with hbot | htop
  · exact Or.inl (f.injective (hbot.trans f.map_bot.symm))
  · exact Or.inr (f.injective (htop.trans f.map_top.symm))

/-- General flat-product embedding characterization of irreducibility: a non-flat quasi-Boolean
algebra `Q : Type u` is irreducible if and only if it embeds into `QB2 × F` for some flat
quasi-Boolean algebra `F : Type u`. -/
theorem isIrreducibleQB_iff_exists_flat_embedding {Q : Type u} [QuasiBooleanAlgebra Q]
    (hQ : ¬ IsFlat Q) :
    IsIrreducibleQB Q ↔
      ∃ (F : Type u) (_ : QuasiBooleanAlgebra F),
        IsFlat F ∧ Nonempty (QBEmbedding Q (QB2 × F)) := by
  refine ⟨fun hIrr ↦ ?_, ?_⟩
  · refine ⟨QuotTau Q, inferInstance, isFlat_quotTau Q, ⟨?_⟩⟩
    exact (subdirectEmbedding Q).trans
      (QBIso.prodCongr (quotChiIsoQB2OfIrreducible hIrr) (QBIso.refl (QuotTau Q))).toQBEmbedding
  · rintro ⟨F, instF, hF, ⟨f⟩⟩
    exact @isIrreducibleQB_of_qbEmbedding_qb2_prod Q F _ instF hQ hF f

/-- Construct a `QB`-isomorphism `QB2 × F ≅ Q` from an irreducible quasi-Boolean algebra `Q`, a
flat quasi-Boolean algebra `F`, and a basepoint-preserving equivalence `α : F ≃ cloud (⊥ : Q)`. -/
noncomputable def qbIsoOfCloudBotEquiv {Q : Type*} {F : Type*} [QuasiBooleanAlgebra Q]
    [QuasiBooleanAlgebra F] (hQ : IsIrreducibleQB Q) (hF : IsFlat F)
    (α : F ≃ cloud (⊥ : Q)) (hα : (α ⊥ : Q) = ⊥) : QBIso (QB2 × F) Q := by
  classical
  let toQ : QB2 × F → Q
    | (.zero, z) => (α z).1
    | (.one, z) => (α zᶜ).1ᶜ
  have hbot_sup (z : F) : (α z).1 ⊔ (α z).1 = ⊥ :=
    (mem_cloud_iff.mp (α z).2).symm.trans bot_sup_self
  have htop_sup (z : F) : (α z).1ᶜ ⊔ (α z).1ᶜ = ⊤ := by
    rw [← compl_sup_self_eq, hbot_sup z, compl_bot_eq_top]
  have hcompl_bot_F : (⊥ : F)ᶜ = ⊥ := by
    rw [compl_bot_eq_top, (isFlat_iff F).mp hF]
  have hmap_compl (p : QB2 × F) : toQ pᶜ = (toQ p)ᶜ := by
    rcases p with ⟨_ | _, z⟩
    · change (α zᶜᶜ).1ᶜ = (α z).1ᶜ
      rw [QuasiBooleanAlgebra.compl_compl]
    · change (α zᶜ).1 = (α zᶜ).1ᶜᶜ
      rw [QuasiBooleanAlgebra.compl_compl]
  have hmap_sup (p q : QB2 × F) : toQ (p ⊔ q) = toQ p ⊔ toQ q := by
    rcases p with ⟨b₁, z₁⟩
    rcases q with ⟨b₂, z₂⟩
    have hz : z₁ ⊔ z₂ = ⊥ := sup_eq_bot_of_isFlat hF z₁ z₂
    cases b₁ <;> cases b₂
    · change (α (z₁ ⊔ z₂)).1 = (α z₁).1 ⊔ (α z₂).1
      rw [hz, hα, ← sup_sup_idem_left, ← QuasiLattice.sup_sup_idem_right, hbot_sup, hbot_sup,
        bot_sup_self]
    · change (α (z₁ ⊔ z₂)ᶜ).1ᶜ = (α z₁).1 ⊔ (α z₂ᶜ).1ᶜ
      rw [hz, hcompl_bot_F, hα, compl_bot_eq_top, ← sup_sup_idem_left,
        ← QuasiLattice.sup_sup_idem_right, hbot_sup, htop_sup, QuasiBooleanAlgebra.sup_top]
    · change (α (z₁ ⊔ z₂)ᶜ).1ᶜ = (α z₁ᶜ).1ᶜ ⊔ (α z₂).1
      rw [hz, hcompl_bot_F, hα, compl_bot_eq_top, ← sup_sup_idem_left,
        ← QuasiLattice.sup_sup_idem_right, htop_sup, hbot_sup, top_sup]
    · change (α (z₁ ⊔ z₂)ᶜ).1ᶜ = (α z₁ᶜ).1ᶜ ⊔ (α z₂ᶜ).1ᶜ
      rw [hz, hcompl_bot_F, hα, compl_bot_eq_top, ← sup_sup_idem_left,
        ← QuasiLattice.sup_sup_idem_right, htop_sup, htop_sup, top_sup]
  have hmap_inf (p q : QB2 × F) : toQ (p ⊓ q) = toQ p ⊓ toQ q := by
    apply qb_compl_injective
    rw [← hmap_compl, compl_inf_distrib, hmap_sup, hmap_compl, hmap_compl, compl_inf_distrib]
  have hbij : Function.Bijective toQ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b₁, z₁⟩ ⟨b₂, z₂⟩ h
      cases b₁ <;> cases b₂
      · exact Prod.ext rfl (α.injective (Subtype.ext h))
      · exfalso
        change (α z₁).1 = (α z₂ᶜ).1ᶜ at h
        have h₁ : (α z₁).1 ∈ cloud (⊥ : Q) := (α z₁).2
        have h₂ : (α z₂ᶜ).1ᶜ ∈ cloud (⊤ : Q) := by
          simpa only [compl_bot_eq_top] using compl_mem_cloud_compl (α z₂ᶜ).2
        rw [← h] at h₂
        exact Set.disjoint_left.mp (disjoint_cloud_bot_cloud_top hQ) h₁ h₂
      · exfalso
        change (α z₁ᶜ).1ᶜ = (α z₂).1 at h
        have h₁ : (α z₁ᶜ).1ᶜ ∈ cloud (⊤ : Q) := by
          simpa only [compl_bot_eq_top] using compl_mem_cloud_compl (α z₁ᶜ).2
        have h₂ : (α z₂).1 ∈ cloud (⊥ : Q) := (α z₂).2
        rw [h] at h₁
        exact Set.disjoint_left.mp (disjoint_cloud_bot_cloud_top hQ) h₂ h₁
      · have hz : z₁ᶜ = z₂ᶜ := α.injective (Subtype.ext (qb_compl_injective h))
        exact Prod.ext rfl (qb_compl_injective hz)
    · intro x
      have hx_univ : x ∈ cloud (⊥ : Q) ∪ cloud (⊤ : Q) := by
        rw [cloud_bot_union_cloud_top_eq_univ hQ]
        trivial
      rcases hx_univ with hx0 | hx1
      · refine ⟨(.zero, α.symm ⟨x, hx0⟩), ?_⟩
        change (α (α.symm ⟨x, hx0⟩)).1 = x
        simp
      · have hxc0 : xᶜ ∈ cloud (⊥ : Q) := by
          simpa only [compl_top_eq_bot] using compl_mem_cloud_compl hx1
        refine ⟨(.one, (α.symm ⟨xᶜ, hxc0⟩)ᶜ), ?_⟩
        change (α (α.symm ⟨xᶜ, hxc0⟩)ᶜᶜ).1ᶜ = x
        simp
  let hom : QBHom (QB2 × F) Q := ⟨toQ, hmap_sup, hmap_inf, hmap_compl, hα⟩
  exact QBIso.ofBijective (f := hom) hbij

/-- General flat-product isomorphism characterization of irreducibility: a non-flat quasi-Boolean
algebra `Q : Type u` is irreducible if and only if `Q` is `QB`-isomorphic to `QB2 × F` for some
flat quasi-Boolean algebra `F : Type u`. -/
theorem isIrreducibleQB_iff_exists_flat_iso {Q : Type u} [QuasiBooleanAlgebra Q]
    (hQ : ¬ IsFlat Q) :
    IsIrreducibleQB Q ↔
      ∃ (F : Type u) (_ : QuasiBooleanAlgebra F), IsFlat F ∧ Nonempty (QBIso Q (QB2 × F)) := by
  refine ⟨fun hIrr ↦ ?_, ?_⟩
  · let instF : QuasiBooleanAlgebra (cloud (⊥ : Q)) :=
      QuasiBooleanAlgebra.ofFlat ⟨⊥, self_mem_cloud ⊥⟩ id rfl (fun _ ↦ rfl)
    refine ⟨cloud (⊥ : Q), instF, rfl, ⟨?_⟩⟩
    exact (@qbIsoOfCloudBotEquiv Q (cloud (⊥ : Q)) _ instF hIrr rfl
      (Equiv.refl _) rfl).symm
  · rintro ⟨F, instF, hF, ⟨e⟩⟩
    exact @isIrreducibleQB_of_qbEmbedding_qb2_prod Q F _ instF hQ hF e.toQBEmbedding

/-- Cardinality of `cloud ⊥` in a finite irreducible quasi-Boolean algebra satisfies
`Fintype.card Q = 2 * Fintype.card (cloud (⊥ : Q))`. -/
private lemma card_eq_two_mul_card_cloud_bot {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    (hQ : IsIrreducibleQB Q) : by
      classical exact Fintype.card Q = 2 * Fintype.card (cloud (⊥ : Q)) := by
  classical
  let instF : QuasiBooleanAlgebra (cloud (⊥ : Q)) :=
    QuasiBooleanAlgebra.ofFlat ⟨⊥, self_mem_cloud ⊥⟩ id rfl (fun _ ↦ rfl)
  let iso := @qbIsoOfCloudBotEquiv Q (cloud (⊥ : Q)) _ instF hQ rfl (Equiv.refl _) rfl
  rw [← Fintype.card_congr iso.toEquiv, Fintype.card_prod, QB2.card_eq]

/-- For every finite irreducible quasi-Boolean algebra `Q`, there exists `k : ℕ` such that
`Fintype.card Q = 2 * k + 2`, `QuotTau Q` is `QB`-isomorphic to `FlatOdd k`, and `Q` embeds into
`QB2 × FlatOdd k`. -/
theorem exists_quotTau_iso_flatOdd_of_isIrreducibleQB {Q : Type*} [QuasiBooleanAlgebra Q]
    [Fintype Q] (hQ : IsIrreducibleQB Q) :
    ∃ k : ℕ, Fintype.card Q = 2 * k + 2 ∧ Nonempty (QBIso (QuotTau Q) (FlatOdd k)) ∧
      Nonempty (QBEmbedding Q (QB2 × FlatOdd k)) := by
  classical
  let S₀ := {x : Q // x ∈ cloud (⊥ : Q) ∧ x ≠ ⊥}
  let k := Fintype.card S₀
  let e₀ : Fin k ≃ S₀ := (Fintype.equivFin S₀).symm
  have hcard_cloud : Fintype.card (cloud (⊥ : Q)) = k + 1 := by
    let eqv : Option S₀ ≃ cloud (⊥ : Q) :=
      { toFun := fun | none => ⟨⊥, self_mem_cloud ⊥⟩ | some u => ⟨u.1, u.2.1⟩
        invFun := fun y ↦ if hy : y.1 = ⊥ then none else some ⟨y.1, y.2, hy⟩
        left_inv := fun | none => by simp | some u => by simp [u.2.2]
        right_inv := fun y ↦ by
          by_cases hy : y.1 = ⊥
          · simp only [hy, ↓reduceDIte]
            exact Subtype.ext hy.symm
          · simp [hy] }
    rw [← Fintype.card_congr eqv, Fintype.card_option]
  have hcard_Q : Fintype.card Q = 2 * k + 2 := by
    have h := card_eq_two_mul_card_cloud_bot hQ
    omega
  have he₀_irreg (i : Fin k) : ¬ IsRegular (e₀ i).1 := fun hreg ↦
    (e₀ i).2.2 <| hreg.sup_eq_self.symm.trans
      ((mem_cloud_iff.mp (e₀ i).2.1).symm.trans bot_sup_self)
  have he₀_compl_irreg (i : Fin k) : ¬ IsRegular (e₀ i).1ᶜ := fun hreg ↦
    he₀_irreg i (isRegular_compl_iff.mp hreg)
  have hmk_eq_of_irreg {a b : Q} (ha : ¬ IsRegular a)
      (hab : (tauCon Q).mkQuot a = (tauCon Q).mkQuot b) : a = b := by
    rcases tauCon_iff.mp (QBCon.mkQuot_eq_iff.mp hab) with rfl | ⟨hra, _⟩
    · rfl
    · exact False.elim (ha hra)
  have hdisj_pos_neg (i j : Fin k) : (e₀ i).1 ≠ (e₀ j).1ᶜ := fun h ↦ by
    have h₁ : (e₀ i).1 ∈ cloud (⊥ : Q) := (e₀ i).2.1
    have h₂ : (e₀ j).1ᶜ ∈ cloud (⊤ : Q) := by
      simpa only [compl_bot_eq_top] using compl_mem_cloud_compl (e₀ j).2.1
    exact Set.disjoint_left.mp (disjoint_cloud_bot_cloud_top hQ) h₁ (h ▸ h₂)
  let φ : FlatOdd k → QuotTau Q
    | .zero => ⊥
    | .pos i => (tauCon Q).mkQuot (e₀ i).1
    | .neg i => (tauCon Q).mkQuot (e₀ i).1ᶜ
  have hφ_compl (u : FlatOdd k) : φ uᶜ = (φ u)ᶜ := by
    cases u with
    | zero =>
        change (tauCon Q).mkQuot ⊥ = ((tauCon Q).mkQuot ⊥)ᶜ
        rw [← QBHomClass.map_compl, compl_bot_eq_top]
        exact ((isFlat_iff (QuotTau Q)).mp (isFlat_quotTau Q)).symm
    | pos i => exact (QBHomClass.map_compl (tauCon Q).mkQuot (e₀ i).1).symm
    | neg i =>
        rw [← QBHomClass.map_compl, QuasiBooleanAlgebra.compl_compl]
        rfl
  have hφ_sup (u v : FlatOdd k) : φ (u ⊔ v) = φ u ⊔ φ v := by
    rw [sup_eq_bot_of_isFlat (FlatOdd.isFlat_flatOdd k),
      sup_eq_bot_of_isFlat (isFlat_quotTau Q)]
  have hφ_inf (u v : FlatOdd k) : φ (u ⊓ v) = φ u ⊓ φ v := by
    rw [inf_eq_bot_of_isFlat (FlatOdd.isFlat_flatOdd k),
      inf_eq_bot_of_isFlat (isFlat_quotTau Q)]
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      cases u <;> cases v
      · rfl
      · exact False.elim (he₀_irreg _ (hmk_eq_of_irreg (he₀_irreg _) huv.symm ▸ isRegular_bot))
      · exact False.elim (he₀_compl_irreg _
          (hmk_eq_of_irreg (he₀_compl_irreg _) huv.symm ▸ isRegular_bot))
      · exact False.elim (he₀_irreg _ (hmk_eq_of_irreg (he₀_irreg _) huv ▸ isRegular_bot))
      · exact congrArg FlatOdd.pos
          (e₀.injective (Subtype.ext (hmk_eq_of_irreg (he₀_irreg _) huv)))
      · exact False.elim (hdisj_pos_neg _ _ (hmk_eq_of_irreg (he₀_irreg _) huv))
      · exact False.elim (he₀_compl_irreg _
          (hmk_eq_of_irreg (he₀_compl_irreg _) huv ▸ isRegular_bot))
      · exact False.elim (hdisj_pos_neg _ _ (hmk_eq_of_irreg (he₀_compl_irreg _) huv).symm)
      · exact congrArg FlatOdd.neg (e₀.injective
          (Subtype.ext (qb_compl_injective (hmk_eq_of_irreg (he₀_compl_irreg _) huv))))
    · refine QBCon.Quotient.ind fun x ↦ ?_
      by_cases hx : IsRegular x
      · exact ⟨.zero, QBCon.mkQuot_eq_iff.mpr (tauCon_iff.mpr (Or.inr ⟨isRegular_bot, hx⟩))⟩
      · have hx_ne_bot : x ≠ ⊥ := fun h ↦ hx (h ▸ isRegular_bot)
        have hx_ne_top : x ≠ ⊤ := fun h ↦ hx (h ▸ isRegular_top)
        have hx_univ : x ∈ cloud (⊥ : Q) ∪ cloud (⊤ : Q) := by
          rw [cloud_bot_union_cloud_top_eq_univ hQ]
          trivial
        rcases hx_univ with hx0 | hx1
        · refine ⟨.pos (e₀.symm ⟨x, hx0, hx_ne_bot⟩), ?_⟩
          change (tauCon Q).mkQuot (e₀ (e₀.symm ⟨x, hx0, hx_ne_bot⟩)).1 = (tauCon Q).mkQuot x
          simp
        · have hxc0 : xᶜ ∈ cloud (⊥ : Q) := by
            simpa only [compl_top_eq_bot] using compl_mem_cloud_compl hx1
          have hxc_ne_bot : xᶜ ≠ ⊥ := fun h ↦ hx_ne_top (by simpa using congrArg Compl.compl h)
          refine ⟨.neg (e₀.symm ⟨xᶜ, hxc0, hxc_ne_bot⟩), ?_⟩
          change (tauCon Q).mkQuot (e₀ (e₀.symm ⟨xᶜ, hxc0, hxc_ne_bot⟩)).1ᶜ =
            (tauCon Q).mkQuot x
          simp
  let φHom : QBHom (FlatOdd k) (QuotTau Q) := ⟨φ, hφ_sup, hφ_inf, hφ_compl, rfl⟩
  let isoTau : QBIso (QuotTau Q) (FlatOdd k) := (QBIso.ofBijective (f := φHom) hφ_bij).symm
  let emb : QBEmbedding Q (QB2 × FlatOdd k) :=
    (subdirectEmbedding Q).trans
      (QBIso.prodCongr (quotChiIsoQB2OfIrreducible hQ) isoTau).toQBEmbedding
  exact ⟨k, hcard_Q, ⟨isoTau⟩, ⟨emb⟩⟩

/-- Repaired finite-case embedding characterization: a finite non-flat quasi-Boolean algebra `Q` is
irreducible if and only if `Q` embeds into `QB2 × FlatOdd k` for some `k : ℕ`. -/
theorem isIrreducibleQB_iff_exists_flatOdd_embedding {Q : Type*} [QuasiBooleanAlgebra Q]
    [Finite Q] (hQ : ¬ IsFlat Q) :
    IsIrreducibleQB Q ↔ ∃ k : ℕ, Nonempty (QBEmbedding Q (QB2 × FlatOdd k)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨fun hIrr ↦ ?_, ?_⟩
  · rcases exists_quotTau_iso_flatOdd_of_isIrreducibleQB hIrr with ⟨k, _, _, hEmb⟩
    exact ⟨k, hEmb⟩
  · rintro ⟨k, ⟨f⟩⟩
    exact isIrreducibleQB_of_qbEmbedding_qb2_prod hQ (FlatOdd.isFlat_flatOdd k) f

/-- Countably infinite flat quasi-Boolean algebra carrier on `ℕ` with trivial involution `id`. -/
def FlatNat : Type := ℕ

namespace FlatNat

/-- `FlatNat` is infinite. -/
instance instInfinite : Infinite FlatNat := inferInstanceAs (Infinite ℕ)

/-- Flat quasi-Boolean algebra structure on `FlatNat` with `⊥ = ⊤ = 0` and `xᶜ = x`. -/
instance instQuasiBooleanAlgebra : QuasiBooleanAlgebra FlatNat :=
  QuasiBooleanAlgebra.ofFlat (0 : ℕ) id rfl (fun _ ↦ rfl)

/-- `FlatNat` is a flat quasi-Boolean algebra. -/
theorem isFlat_flatNat : IsFlat FlatNat := rfl

end FlatNat

/-- The infinite direct product `QB2 × FlatNat` is non-flat. -/
theorem not_isFlat_qb2_prod_flatNat : ¬ IsFlat (QB2 × FlatNat) := not_isFlat_qb2_prod

/-- The infinite direct product `QB2 × FlatNat` is an irreducible quasi-Boolean algebra. -/
theorem isIrreducibleQB_qb2_prod_flatNat : IsIrreducibleQB (QB2 × FlatNat) :=
  isIrreducibleQB_qb2_prod FlatNat.isFlat_flatNat

/-- For every `k : ℕ`, there is no `QB`-embedding of `QB2 × FlatNat` into the finite algebra
`QB2 × FlatOdd k`. -/
theorem isEmpty_qbEmbedding_qb2_prod_flatNat_flatOdd (k : ℕ) :
    IsEmpty (QBEmbedding (QB2 × FlatNat) (QB2 × FlatOdd k)) := by
  refine ⟨fun f ↦ ?_⟩
  have hfin : Finite (QB2 × FlatNat) := Finite.of_injective f f.injective
  exact not_finite (QB2 × FlatNat)

/-- Infinite counterexample showing that embedding an irreducible non-flat `QB`-algebra into
`QB2 × FlatOdd k` (`k : ℕ`) requires finiteness of the algebra. -/
theorem prop3_2_infinite_counterexample :
    ¬ IsFlat (QB2 × FlatNat) ∧ IsIrreducibleQB (QB2 × FlatNat) ∧
      ∀ k : ℕ, IsEmpty (QBEmbedding (QB2 × FlatNat) (QB2 × FlatOdd k)) :=
  ⟨not_isFlat_qb2_prod_flatNat, isIrreducibleQB_qb2_prod_flatNat,
   isEmpty_qbEmbedding_qb2_prod_flatNat_flatOdd⟩

/-- Counterexample on $\mathbf{4}$ (`QB4`): `QB4` is a finite non-flat irreducible quasi-Boolean
algebra whose cardinality is `4 ≠ 4 * k + 2` for all `k : ℕ`, so `QB4` is not `QB`-isomorphic to
`QB2 × FlatOdd k` for any `k : ℕ`. -/
theorem qb4_counterexample_cor3_4 :
    ¬ IsFlat QB4 ∧ IsIrreducibleQB QB4 ∧
      (∀ k : ℕ, Fintype.card QB4 ≠ 4 * k + 2) ∧
      (∀ k : ℕ, IsEmpty (QBIso QB4 (QB2 × FlatOdd k))) := by
  refine ⟨QB4.not_isFlat, isIrreducibleQB_QB4, fun k ↦ by rw [QB4.card_eq]; omega,
    fun k ↦ ⟨fun e ↦ ?_⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  rw [QB4.card_eq, Fintype.card_prod, QB2.card_eq, FlatOdd.card_eq] at hcard
  omega

/-- Sharp characterization of finite direct products `QB2 × FlatOdd k`: a finite non-flat
quasi-Boolean algebra `Q` is `QB`-isomorphic to `QB2 × FlatOdd k` for some `k : ℕ` if and only if
`Q` is irreducible and `Fintype.card Q = 4 * k + 2` for some `k : ℕ`. -/
theorem exists_qbIso_qb2_prod_flatOdd_iff {Q : Type*} [QuasiBooleanAlgebra Q] [Fintype Q]
    (hQ : ¬ IsFlat Q) :
    (∃ k : ℕ, Nonempty (QBIso Q (QB2 × FlatOdd k))) ↔
      (IsIrreducibleQB Q ∧ ∃ k : ℕ, Fintype.card Q = 4 * k + 2) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨e⟩⟩
    refine ⟨isIrreducibleQB_of_qbEmbedding_qb2_prod hQ (FlatOdd.isFlat_flatOdd k) e.toQBEmbedding,
      k, ?_⟩
    have hcard := Fintype.card_congr e.toEquiv
    rw [Fintype.card_prod, QB2.card_eq, FlatOdd.card_eq] at hcard
    omega
  · rintro ⟨hIrr, k, hcard⟩
    have hcloud_card : Fintype.card (FlatOdd k) = Fintype.card (cloud (⊥ : Q)) := by
      have h := card_eq_two_mul_card_cloud_bot hIrr
      rw [FlatOdd.card_eq]; omega
    let e₀ : FlatOdd k ≃ cloud (⊥ : Q) := Fintype.equivOfCardEq hcloud_card
    let α : FlatOdd k ≃ cloud (⊥ : Q) :=
      (Equiv.swap (⊥ : FlatOdd k) (e₀.symm ⟨⊥, self_mem_cloud ⊥⟩)).trans e₀
    have hα : (α ⊥ : Q) = ⊥ := by
      change (e₀ (Equiv.swap (⊥ : FlatOdd k) (e₀.symm ⟨⊥, self_mem_cloud ⊥⟩) ⊥)).1 = ⊥; simp
    exact ⟨k, ⟨(qbIsoOfCloudBotEquiv hIrr (FlatOdd.isFlat_flatOdd k) α hα).symm⟩⟩

/-- Explicit `QB`-isomorphism $\mathbf{6} \cong \mathbf{2} \times \mathbf{F}_3$
(`QB6 ≅ QB2 × FlatOdd 1`), witnessing the positive $k = 1$ (`4 * 1 + 2 = 6`) case. -/
def qb6IsoQB2ProdFlatOddOne : QBIso QB6 (QB2 × FlatOdd 1) where
  toFun | .zero => (.zero, .zero) | .a => (.zero, .pos 0) | .e => (.zero, .neg 0)
        | .f => (.one, .pos 0) | .b => (.one, .neg 0) | .one => (.one, .zero)
  invFun | (.zero, .zero) => .zero | (.zero, .pos _) => .a | (.zero, .neg _) => .e
         | (.one, .pos _) => .f | (.one, .neg _) => .b | (.one, .zero) => .one
  left_inv x := by cases x <;> rfl
  right_inv | (.zero, .zero) | (.zero, .pos ⟨0, _⟩) | (.zero, .neg ⟨0, _⟩)
            | (.one, .pos ⟨0, _⟩) | (.one, .neg ⟨0, _⟩) | (.one, .zero) => rfl
  map_sup' := by decide
  map_inf' := by decide
  map_compl' := by decide
  map_bot' := rfl

end Papers.arxiv_2510_23094
