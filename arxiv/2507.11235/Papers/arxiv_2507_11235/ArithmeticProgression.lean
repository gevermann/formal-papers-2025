module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Boris Khesin, Tanya Khovanova, "SET!
   From Groups to Games", arXiv:2507.11235 (v1), https://arxiv.org/abs/2507.11235v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2507_11235.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arithmetic-Progression SET Variants and Cap-Set Game Design

This module formalizes the group-theoretic arithmetic-progression SET variants and game-design
properties studied in Khesin and Khovanova, *SET! From Groups to Games* (`arXiv:2507.11235v1`,
Sections 4–5).

## Main results

- `Papers.arxiv_2507_11235.isAPTriple_iff_eq_mul_inv_mul`,
  `Papers.arxiv_2507_11235.isAddAPTriple_iff_eq_sub_add`,
  `Papers.arxiv_2507_11235.isAddAPTriple_zmod3_iff_isAddIdentityTriple`,
  `Papers.arxiv_2507_11235.existsUnique_apTriple_completion`: algebraic characterizations of
  three-term arithmetic progressions $b a^{-1} = c b^{-1}$, equivalence with zero-sum sets in
  $(\mathbb{Z}/3\mathbb{Z})^\iota$, and unique completion $c = b a^{-1} b$.
- `Papers.arxiv_2507_11235.isAPTriple_mul_left`,
  `Papers.arxiv_2507_11235.isAPTriple_mul_right`,
  `Papers.arxiv_2507_11235.isAPTriple_bi_translate`: left, right, and two-sided bitorsor
  translation invariance of arithmetic-progression sets.
- `Papers.arxiv_2507_11235.isTorsorAPTriple_self_iff`,
  `Papers.arxiv_2507_11235.isAddTorsorAPTriple_self_iff`,
  `Papers.arxiv_2507_11235.isTorsorAPTriple_iff_smul`,
  `Papers.arxiv_2507_11235.isAddTorsorAPTriple_iff_vadd`,
  `Papers.arxiv_2507_11235.existsUnique_torsorAPTriple_completion`,
  `Papers.arxiv_2507_11235.existsUnique_addTorsorAPTriple_completion`,
  `Papers.arxiv_2507_11235.isTorsorAPTriple_symm`,
  `Papers.arxiv_2507_11235.isAddTorsorAPTriple_symm`,
  `Papers.arxiv_2507_11235.isTorsorAPTriple_smul_left_iff`,
  `Papers.arxiv_2507_11235.isAddTorsorAPTriple_vadd_left_iff`,
  `Papers.arxiv_2507_11235.isTorsorAPTriple_iff_exists_smul_step`,
  `Papers.arxiv_2507_11235.isAddTorsorAPTriple_iff_exists_vadd_step`,
  `Papers.arxiv_2507_11235.torsorAPTriple_completion_eq_first_iff`,
  `Papers.arxiv_2507_11235.addTorsorAPTriple_completion_eq_first_iff`: canonical Mathlib
  `Torsor` and `AddTorsor` formulations requiring no distinguished identity card.
- `Papers.arxiv_2507_11235.ap_completion_eq_first_iff`,
  `Papers.arxiv_2507_11235.ap_completion_eq_first_iff_orderOf`,
  `Papers.arxiv_2507_11235.ap_completion_ne_of_no_order_two`,
  `Papers.arxiv_2507_11235.ap_completion_eq_first_of_forall_sq_eq_one`,
  `Papers.arxiv_2507_11235.zmod4_cube_ap_nontrivial_and_collides`: order-2 self-collision
  analysis ($c = a \iff (b a^{-1})^2 = 1$), ruling out ProSet $(\mathbb{Z}/2\mathbb{Z})^6$ while
  allowing nontrivial sets alongside collisions in $(\mathbb{Z}/4\mathbb{Z})^3$ and collision-free
  play in $(\mathbb{Z}/5\mathbb{Z})^3$.
- `Papers.arxiv_2507_11235.c53t_ap_figure_example`: verification of the concrete C53T
  arithmetic-progression set $(0, 3, 4), (4, 4, 1), (3, 0, 3) \in (\mathbb{Z}/5\mathbb{Z})^3$.
- `Papers.arxiv_2507_11235.isAPTriple_all_perms_of_cube_eq_one`,
  `Papers.arxiv_2507_11235.isAPTriple_all_perms_of_orderOf_three`: full $S_3$-permutation
  invariance of an arithmetic-progression triple whenever $b a^{-1}$ has order $3$.
- `Papers.arxiv_2507_11235.mem_of_not_hasAP_of_insert_hasAP`: single-card addition cap-set
  property showing that adding one card to a set-free table forces every newly formed set to
  contain the added card.

## Source correspondence

- Section 4 (`sec:ap`), lines 214–216: `isAPTriple_iff_eq_mul_inv_mul`,
  `isAddAPTriple_iff_eq_sub_add`, `isAddAPTriple_zmod3_iff_isAddIdentityTriple`,
  `existsUnique_apTriple_completion`.
- Section 4 (`sec:ap`), line 218: `isAPTriple_mul_left`, `isAPTriple_mul_right`,
  `isAPTriple_bi_translate`, `isTorsorAPTriple_self_iff`, `isAddTorsorAPTriple_self_iff`,
  `isTorsorAPTriple_iff_smul`, `isAddTorsorAPTriple_iff_vadd`,
  `existsUnique_torsorAPTriple_completion`, `existsUnique_addTorsorAPTriple_completion`,
  `isTorsorAPTriple_symm`, `isAddTorsorAPTriple_symm`, `isTorsorAPTriple_smul_left_iff`,
  `isAddTorsorAPTriple_vadd_left_iff`, `isTorsorAPTriple_iff_exists_smul_step`,
  `isAddTorsorAPTriple_iff_exists_vadd_step`.
- Section 4 (`sec:ap`), lines 220, 253, 324: `ap_completion_eq_first_iff`,
  `ap_completion_eq_first_iff_orderOf`, `ap_completion_ne_of_no_order_two`,
  `ap_completion_eq_first_of_forall_sq_eq_one`, `zmod4_cube_ap_nontrivial_and_collides`.
- Section 4 (`sec:ap`), lines 222–251 (Figure 7): `c53t_ap_figure_example`.
- Section 4 (`sec:ap`), line 326: `isAPTriple_all_perms_of_cube_eq_one`,
  `isAPTriple_all_perms_of_orderOf_three`.
- Section 5 (`sec:good`), line 347: `mem_of_not_hasAP_of_insert_hasAP`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_11235

public section

/-! ### Basic Characterizations and $(\mathbb{Z}/3\mathbb{Z})^\iota$ Equivalence (`sec:ap`) -/

/-- Three elements `(a, b, c)` in a group form an arithmetic-progression set iff
$c = b a^{-1} b$. -/
theorem isAPTriple_iff_eq_mul_inv_mul {G : Type*} [Group G] (a b c : G) :
    IsAPTriple a b c ↔ c = b * a⁻¹ * b := by
  rw [isAPTriple_iff]
  constructor
  · intro h
    calc
      c = c * b⁻¹ * b := (inv_mul_cancel_right c b).symm
      _ = b * a⁻¹ * b := by rw [h]
  · intro h
    rw [h, mul_inv_cancel_right]

/-- Three elements `(a, b, c)` in an additive group form an arithmetic-progression set iff
$c = b - a + b$. -/
theorem isAddAPTriple_iff_eq_sub_add {G : Type*} [AddGroup G] (a b c : G) :
    IsAddAPTriple a b c ↔ c = b - a + b := by
  rw [isAddAPTriple_iff]
  constructor
  · intro h
    calc
      c = c - b + b := (sub_add_cancel c b).symm
      _ = b - a + b := by rw [h]
  · intro h
    rw [h, add_sub_cancel_right]

/-- In any vector space $(\mathbb{Z}/3\mathbb{Z})^\iota$, three elements form an additive
arithmetic progression $b - a = c - b$ iff they sum to zero $a + b + c = 0$. -/
theorem isAddAPTriple_zmod3_iff_isAddIdentityTriple {ι : Type*} (a b c : ι → ZMod 3) :
    IsAddAPTriple a b c ↔ IsAddIdentityTriple a b c := by
  rw [isAddAPTriple_iff, isAddIdentityTriple_iff, funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hid : a i + b i + c i = (c i - b i) - (b i - a i) + 3 * b i := by ring
  rw [h3, zero_mul, add_zero] at hid
  rw [hid, sub_eq_zero, eq_comm]

/-- Specialization of `isAddAPTriple_zmod3_iff_isAddIdentityTriple` to the 81-card classical SET
deck $(\mathbb{Z}/3\mathbb{Z})^4$. -/
theorem isAddAPTriple_classicSet_iff_isAddIdentityTriple (a b c : ClassicSetCard) :
    IsAddAPTriple a b c ↔ IsAddIdentityTriple a b c :=
  isAddAPTriple_zmod3_iff_isAddIdentityTriple a b c

/-- In a commutative group, `(a, b, c)` forms an arithmetic-progression set iff $a c = b^2$. -/
theorem isAPTriple_commGroup_iff_mul_eq_sq {G : Type*} [CommGroup G] (a b c : G) :
    IsAPTriple a b c ↔ a * c = b ^ 2 := by
  rw [isAPTriple_iff_eq_mul_inv_mul]
  constructor
  · intro h
    rw [h, mul_comm b a⁻¹, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, sq]
  · intro h
    calc
      c = a⁻¹ * (a * c) := (inv_mul_cancel_left a c).symm
      _ = a⁻¹ * (b * b) := by rw [h, sq]
      _ = b * a⁻¹ * b := by rw [← mul_assoc, mul_comm a⁻¹ b]

/-- In an additive commutative group, `(a, b, c)` forms an arithmetic-progression set iff
$a + c = 2 \cdot b$. -/
theorem isAddAPTriple_addCommGroup_iff_add_eq_two_nsmul {G : Type*} [AddCommGroup G]
    (a b c : G) :
    IsAddAPTriple a b c ↔ a + c = 2 • b := by
  rw [isAddAPTriple_iff_eq_sub_add, two_nsmul]
  constructor
  · intro h
    rw [h, sub_eq_add_neg, add_comm b (-a), ← add_assoc, ← add_assoc, add_neg_cancel, zero_add]
  · intro h
    calc
      c = -a + (a + c) := (neg_add_cancel_left a c).symm
      _ = -a + (b + b) := by rw [h]
      _ = b - a + b := by rw [sub_eq_add_neg, ← add_assoc, add_comm (-a) b]

/-- For any two ordered cards `a` and `b` in a group `G`, there exists a unique third card `c`
completing an arithmetic-progression set `(a, b, c)`. -/
theorem existsUnique_apTriple_completion {G : Type*} [Group G] (a b : G) :
    ∃! c : G, IsAPTriple a b c := by
  refine ⟨b * a⁻¹ * b, (isAPTriple_iff_eq_mul_inv_mul a b _).mpr rfl, ?_⟩
  intro c hc
  exact (isAPTriple_iff_eq_mul_inv_mul a b c).mp hc

/-- For any two ordered cards `a` and `b` in an additive group `G`, there exists a unique third
card `c` completing an additive arithmetic-progression set `(a, b, c)`. -/
theorem existsUnique_addAPTriple_completion {G : Type*} [AddGroup G] (a b : G) :
    ∃! c : G, IsAddAPTriple a b c := by
  refine ⟨b - a + b, (isAddAPTriple_iff_eq_sub_add a b _).mpr rfl, ?_⟩
  intro c hc
  exact (isAddAPTriple_iff_eq_sub_add a b c).mp hc

/-- Reversing the order of an arithmetic-progression triple `(a, b, c)` always yields an
arithmetic-progression triple `(c, b, a)`. -/
theorem isAPTriple_symm {G : Type*} [Group G] {a b c : G} (h : IsAPTriple a b c) :
    IsAPTriple c b a := by
  rw [isAPTriple_iff] at h ⊢
  calc
    b * c⁻¹ = (c * b⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
    _ = (b * a⁻¹)⁻¹ := by rw [h]
    _ = a * b⁻¹ := by rw [mul_inv_rev, inv_inv]

/-- Reversing the order of an additive arithmetic-progression triple `(a, b, c)` always yields an
additive arithmetic-progression triple `(c, b, a)`. -/
theorem isAddAPTriple_symm {G : Type*} [AddGroup G] {a b c : G} (h : IsAddAPTriple a b c) :
    IsAddAPTriple c b a := by
  rw [isAddAPTriple_iff] at h ⊢
  calc
    b - c = -(c - b) := (neg_sub c b).symm
    _ = -(b - a) := by rw [h]
    _ = a - b := neg_sub b a

/-! ### Bitorsor Translation Invariance (`sec:ap`) -/

/-- Left multiplication by `g` preserves and reflects arithmetic-progression triples. -/
theorem isAPTriple_mul_left_iff {G : Type*} [Group G] (g a b c : G) :
    IsAPTriple (g * a) (g * b) (g * c) ↔ IsAPTriple a b c := by
  simp only [isAPTriple_iff, mul_inv_rev, ← mul_assoc]
  rw [mul_right_cancel_iff]
  have h1 : g * b * a⁻¹ = g * (b * a⁻¹) := mul_assoc g b a⁻¹
  have h2 : g * c * b⁻¹ = g * (c * b⁻¹) := mul_assoc g c b⁻¹
  rw [h1, h2, mul_left_cancel_iff]

/-- Left translation invariance: `(g * a, g * b, g * c)` is an arithmetic-progression triple
whenever `(a, b, c)` is. -/
theorem isAPTriple_mul_left {G : Type*} [Group G] (g : G) {a b c : G} (h : IsAPTriple a b c) :
    IsAPTriple (g * a) (g * b) (g * c) :=
  (isAPTriple_mul_left_iff g a b c).mpr h

/-- Right multiplication by `k` preserves and reflects arithmetic-progression triples. -/
theorem isAPTriple_mul_right_iff {G : Type*} [Group G] (k a b c : G) :
    IsAPTriple (a * k) (b * k) (c * k) ↔ IsAPTriple a b c := by
  simp only [isAPTriple_iff, mul_inv_rev, mul_assoc]
  rw [mul_inv_cancel_left, mul_inv_cancel_left]

/-- Right translation invariance: `(a * k, b * k, c * k)` is an arithmetic-progression triple
whenever `(a, b, c)` is. -/
theorem isAPTriple_mul_right {G : Type*} [Group G] (k : G) {a b c : G} (h : IsAPTriple a b c) :
    IsAPTriple (a * k) (b * k) (c * k) :=
  (isAPTriple_mul_right_iff k a b c).mpr h

/-- Two-sided bitorsor translation invariance: `(g * a * k, g * b * k, g * c * k)` is an
arithmetic-progression triple whenever `(a, b, c)` is. -/
theorem isAPTriple_bi_translate {G : Type*} [Group G] (g k : G) {a b c : G}
    (h : IsAPTriple a b c) :
    IsAPTriple (g * a * k) (g * b * k) (g * c * k) :=
  isAPTriple_mul_right k (isAPTriple_mul_left g h)

/-- Left addition by `g` preserves and reflects additive arithmetic-progression triples. -/
theorem isAddAPTriple_add_left_iff {G : Type*} [AddGroup G] (g a b c : G) :
    IsAddAPTriple (g + a) (g + b) (g + c) ↔ IsAddAPTriple a b c := by
  simp only [isAddAPTriple_iff, sub_eq_add_neg, neg_add_rev, ← add_assoc]
  rw [add_right_cancel_iff]
  have h1 : g + b + -a = g + (b + -a) := add_assoc g b (-a)
  have h2 : g + c + -b = g + (c + -b) := add_assoc g c (-b)
  rw [h1, h2, add_left_cancel_iff]

/-- Right addition by `k` preserves and reflects additive arithmetic-progression triples. -/
theorem isAddAPTriple_add_right_iff {G : Type*} [AddGroup G] (k a b c : G) :
    IsAddAPTriple (a + k) (b + k) (c + k) ↔ IsAddAPTriple a b c := by
  simp only [isAddAPTriple_iff, sub_eq_add_neg, neg_add_rev, add_assoc]
  rw [add_neg_cancel_left, add_neg_cancel_left]

/-- Two-sided additive bitorsor translation invariance. -/
theorem isAddAPTriple_bi_translate {G : Type*} [AddGroup G] (g k : G) {a b c : G}
    (h : IsAddAPTriple a b c) :
    IsAddAPTriple (g + a + k) (g + b + k) (g + c + k) :=
  (isAddAPTriple_add_right_iff k (g + a) (g + b) (g + c)).mpr
    ((isAddAPTriple_add_left_iff g a b c).mpr h)

/-! ### Torsor and Additive Torsor Arithmetic-Progression Sets (`sec:ap`) -/

/-- Viewing a group `G` as a torsor over itself (`Group.instTorsor G`),
`IsTorsorAPTriple (G := G) a b c` coincides with `IsAPTriple a b c`. -/
theorem isTorsorAPTriple_self_iff {G : Type*} [Group G] (a b c : G) :
    IsTorsorAPTriple (G := G) a b c ↔ IsAPTriple a b c := by
  simp [isTorsorAPTriple_iff, isAPTriple_iff, sdiv_eq_div, div_eq_mul_inv]

/-- Viewing an additive group `G` as an additive torsor over itself (`AddGroup.instAddTorsor G`),
`IsAddTorsorAPTriple (G := G) a b c` coincides with `IsAddAPTriple a b c`. -/
theorem isAddTorsorAPTriple_self_iff {G : Type*} [AddGroup G] (a b c : G) :
    IsAddTorsorAPTriple (G := G) a b c ↔ IsAddAPTriple a b c := by
  simp [isAddTorsorAPTriple_iff, isAddAPTriple_iff, vsub_eq_sub]

/-- Three cards `(a, b, c)` in a multiplicative `G`-torsor `P` form an arithmetic-progression
set iff $c = (b /ₛ a) \cdot b$. -/
theorem isTorsorAPTriple_iff_smul {G P : Type*} [Group G] [Torsor G P] (a b c : P) :
    IsTorsorAPTriple (G := G) a b c ↔ c = (b /ₛ a) • b := by
  rw [isTorsorAPTriple_iff, eq_comm, eq_smul_iff_sdiv_eq]

/-- Three cards `(a, b, c)` in an additive `G`-torsor `P` form an arithmetic-progression set
iff $c = (b -ᵥ a) +ᵥ b$. -/
theorem isAddTorsorAPTriple_iff_vadd {G P : Type*} [AddGroup G] [AddTorsor G P] (a b c : P) :
    IsAddTorsorAPTriple (G := G) a b c ↔ c = (b -ᵥ a) +ᵥ b := by
  rw [isAddTorsorAPTriple_iff, eq_comm, eq_vadd_iff_vsub_eq]

/-- For any two ordered cards `a` and `b` in a multiplicative `G`-torsor `P`, there exists a
unique third card `c` completing an arithmetic-progression set `(a, b, c)`. -/
theorem existsUnique_torsorAPTriple_completion {G P : Type*} [Group G] [Torsor G P]
    (a b : P) :
    ∃! c : P, IsTorsorAPTriple (G := G) a b c := by
  refine ⟨(b /ₛ a) • b, (isTorsorAPTriple_iff_smul a b _).mpr rfl, ?_⟩
  intro c hc
  exact (isTorsorAPTriple_iff_smul a b c).mp hc

/-- For any two ordered cards `a` and `b` in an additive `G`-torsor `P`, there exists a unique
third card `c` completing an additive arithmetic-progression set `(a, b, c)`. -/
theorem existsUnique_addTorsorAPTriple_completion {G P : Type*} [AddGroup G] [AddTorsor G P]
    (a b : P) :
    ∃! c : P, IsAddTorsorAPTriple (G := G) a b c := by
  refine ⟨(b -ᵥ a) +ᵥ b, (isAddTorsorAPTriple_iff_vadd a b _).mpr rfl, ?_⟩
  intro c hc
  exact (isAddTorsorAPTriple_iff_vadd a b c).mp hc

/-- Reversing the order of a torsor arithmetic-progression triple `(a, b, c)` always yields a
torsor arithmetic-progression triple `(c, b, a)`. -/
theorem isTorsorAPTriple_symm {G P : Type*} [Group G] [Torsor G P] {a b c : P}
    (h : IsTorsorAPTriple (G := G) a b c) :
    IsTorsorAPTriple (G := G) c b a := by
  rw [isTorsorAPTriple_iff] at h ⊢
  rw [← inv_sdiv_eq_sdiv_rev, ← h, inv_sdiv_eq_sdiv_rev]

/-- Reversing the order of an additive torsor arithmetic-progression triple `(a, b, c)` always
yields an additive torsor arithmetic-progression triple `(c, b, a)`. -/
theorem isAddTorsorAPTriple_symm {G P : Type*} [AddGroup G] [AddTorsor G P] {a b c : P}
    (h : IsAddTorsorAPTriple (G := G) a b c) :
    IsAddTorsorAPTriple (G := G) c b a := by
  rw [isAddTorsorAPTriple_iff] at h ⊢
  rw [← neg_vsub_eq_vsub_rev, ← h, neg_vsub_eq_vsub_rev]

/-- Left torsor action by `g : G` preserves and reflects arithmetic-progression triples in `P`
(even when `G` is non-commutative, since $(g \cdot y) /ₛ (g \cdot x) = g (y /ₛ x) g^{-1}$). -/
theorem isTorsorAPTriple_smul_left_iff {G P : Type*} [Group G] [Torsor G P]
    (g : G) (a b c : P) :
    IsTorsorAPTriple (G := G) (g • a) (g • b) (g • c) ↔ IsTorsorAPTriple (G := G) a b c := by
  simp only [isTorsorAPTriple_iff, smul_sdiv_assoc, sdiv_smul_eq_sdiv_div, div_eq_mul_inv]
  rw [mul_right_cancel_iff, mul_left_cancel_iff]

/-- Left torsor action invariance: `(g • a, g • b, g • c)` is a torsor
arithmetic-progression triple whenever `(a, b, c)` is. -/
theorem isTorsorAPTriple_smul_left {G P : Type*} [Group G] [Torsor G P]
    (g : G) {a b c : P} (h : IsTorsorAPTriple (G := G) a b c) :
    IsTorsorAPTriple (G := G) (g • a) (g • b) (g • c) :=
  (isTorsorAPTriple_smul_left_iff g a b c).mpr h

/-- Left additive torsor action by `g : G` preserves and reflects additive
arithmetic-progression triples in `P`. -/
theorem isAddTorsorAPTriple_vadd_left_iff {G P : Type*} [AddGroup G] [AddTorsor G P]
    (g : G) (a b c : P) :
    IsAddTorsorAPTriple (G := G) (g +ᵥ a) (g +ᵥ b) (g +ᵥ c) ↔
      IsAddTorsorAPTriple (G := G) a b c := by
  simp only [isAddTorsorAPTriple_iff, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, sub_eq_add_neg]
  rw [add_right_cancel_iff, add_left_cancel_iff]

/-- Left additive torsor action invariance: `(g +ᵥ a, g +ᵥ b, g +ᵥ c)` is an additive torsor
arithmetic-progression triple whenever `(a, b, c)` is. -/
theorem isAddTorsorAPTriple_vadd_left {G P : Type*} [AddGroup G] [AddTorsor G P]
    (g : G) {a b c : P} (h : IsAddTorsorAPTriple (G := G) a b c) :
    IsAddTorsorAPTriple (G := G) (g +ᵥ a) (g +ᵥ b) (g +ᵥ c) :=
  (isAddTorsorAPTriple_vadd_left_iff g a b c).mpr h

/-- Any step `s : G` and base card `p : P` in a `G`-torsor generate an arithmetic-progression
triple `(p, s • p, (s ^ 2) • p)` without requiring an identity element in `P`. -/
theorem isTorsorAPTriple_of_smul_step {G P : Type*} [Group G] [Torsor G P] (s : G) (p : P) :
    IsTorsorAPTriple (G := G) p (s • p) ((s ^ 2) • p) := by
  rw [isTorsorAPTriple_iff, smul_sdiv, smul_sdiv_smul_cancel_right, sq, mul_div_cancel_right]

/-- Any step `s : G` and base card `p : P` in an additive `G`-torsor generate an additive
arithmetic-progression triple `(p, s +ᵥ p, (2 • s) +ᵥ p)` without requiring a zero card. -/
theorem isAddTorsorAPTriple_of_vadd_step {G P : Type*} [AddGroup G] [AddTorsor G P]
    (s : G) (p : P) :
    IsAddTorsorAPTriple (G := G) p (s +ᵥ p) ((2 • s) +ᵥ p) := by
  rw [isAddTorsorAPTriple_iff, vadd_vsub, vadd_vsub_vadd_cancel_right, two_nsmul,
    add_sub_cancel_right]

/-- An ordered triple `(a, b, c)` in a `G`-torsor `P` forms an arithmetic-progression set iff
it is a step-orbit `(a, s • a, (s ^ 2) • a)` for some `s : G`. -/
theorem isTorsorAPTriple_iff_exists_smul_step {G P : Type*} [Group G] [Torsor G P]
    (a b c : P) :
    IsTorsorAPTriple (G := G) a b c ↔ ∃ s : G, b = s • a ∧ c = (s ^ 2) • a := by
  constructor
  · intro h
    refine ⟨b /ₛ a, (sdiv_smul b a).symm, ?_⟩
    rw [sq, mul_smul, sdiv_smul]
    exact (isTorsorAPTriple_iff_smul a b c).mp h
  · rintro ⟨s, rfl, rfl⟩
    exact isTorsorAPTriple_of_smul_step s a

/-- An ordered triple `(a, b, c)` in an additive `G`-torsor `P` forms an additive
arithmetic-progression set iff it is a step-orbit `(a, s +ᵥ a, (2 • s) +ᵥ a)` for some `s : G`. -/
theorem isAddTorsorAPTriple_iff_exists_vadd_step {G P : Type*} [AddGroup G] [AddTorsor G P]
    (a b c : P) :
    IsAddTorsorAPTriple (G := G) a b c ↔ ∃ s : G, b = s +ᵥ a ∧ c = (2 • s) +ᵥ a := by
  constructor
  · intro h
    refine ⟨b -ᵥ a, (vsub_vadd b a).symm, ?_⟩
    rw [two_nsmul, add_vadd, vsub_vadd]
    exact (isAddTorsorAPTriple_iff_vadd a b c).mp h
  · rintro ⟨s, rfl, rfl⟩
    exact isAddTorsorAPTriple_of_vadd_step s a

/-- In a `G`-torsor `P`, the unique arithmetic-progression completion `(b /ₛ a) • b` collides with
`a` iff `(b /ₛ a) ^ 2 = 1`. -/
theorem torsorAPTriple_completion_eq_first_iff {G P : Type*} [Group G] [Torsor G P]
    (a b : P) :
    (b /ₛ a) • b = a ↔ (b /ₛ a) ^ 2 = 1 := by
  rw [← sdiv_eq_one_iff_eq (G := G), smul_sdiv_assoc, sq]

/-- In an additive `G`-torsor `P`, the unique arithmetic-progression completion `(b -ᵥ a) +ᵥ b`
collides with `a` iff `2 • (b -ᵥ a) = 0`. -/
theorem addTorsorAPTriple_completion_eq_first_iff {G P : Type*} [AddGroup G] [AddTorsor G P]
    (a b : P) :
    (b -ᵥ a) +ᵥ b = a ↔ 2 • (b -ᵥ a) = 0 := by
  rw [← vsub_eq_zero_iff_eq (G := G), vadd_vsub_assoc, two_nsmul]

/-! ### Order-2 Self-Collision Analysis (`sec:ap`) -/

/-- The unique arithmetic-progression completion $c = b a^{-1} b$ collides with the first card
`a` iff $(b a^{-1})^2 = 1$. -/
theorem ap_completion_eq_first_iff {G : Type*} [Group G] (a b : G) :
    b * a⁻¹ * b = a ↔ (b * a⁻¹) ^ 2 = 1 := by
  rw [sq, ← mul_assoc, mul_inv_eq_one]

/-- The unique arithmetic-progression completion $c = b a^{-1} b$ collides with the second card
`b` iff `a = b`. -/
theorem ap_completion_eq_second_iff {G : Type*} [Group G] (a b : G) :
    b * a⁻¹ * b = b ↔ a = b := by
  constructor
  · intro h
    have h1 : b * a⁻¹ = 1 := mul_right_cancel (h.trans (one_mul b).symm)
    exact (mul_inv_eq_one.mp h1).symm
  · intro h
    subst h
    simp

/-- For two distinct cards `a ≠ b` in a group `G`, the completion $b a^{-1} b$ equals `a`
iff $b a^{-1}$ has order `2`. -/
theorem ap_completion_eq_first_iff_orderOf {G : Type*} [Group G] (a b : G)
    (hab : a ≠ b) :
    b * a⁻¹ * b = a ↔ orderOf (b * a⁻¹) = 2 := by
  rw [ap_completion_eq_first_iff]
  refine ⟨fun hsq ↦ orderOf_eq_prime hsq fun h1 ↦ hab (mul_inv_eq_one.mp h1).symm, ?_⟩
  intro ho
  rw [← ho]
  exact pow_orderOf_eq_one (b * a⁻¹)

/-- If `G` has no elements of order 2, then for any distinct cards `a ≠ b`, the unique
arithmetic-progression completion $b a^{-1} b$ is distinct from both `a` and `b`. -/
theorem ap_completion_ne_of_no_order_two {G : Type*} [Group G]
    (h2 : ∀ x : G, x ^ 2 = 1 → x = 1) {a b : G} (hab : a ≠ b) :
    b * a⁻¹ * b ≠ a ∧ b * a⁻¹ * b ≠ b := by
  refine ⟨?_, ?_⟩
  · intro hca
    have h1 : b * a⁻¹ = 1 := h2 (b * a⁻¹) ((ap_completion_eq_first_iff a b).mp hca)
    exact hab (mul_inv_eq_one.mp h1).symm
  · intro hcb
    exact hab ((ap_completion_eq_second_iff a b).mp hcb)

/-- If every element of `G` satisfies $x^2 = 1$, then $b a^{-1} b = a$ for all `a, b : G`, so
every completion collides with the first card. -/
theorem ap_completion_eq_first_of_forall_sq_eq_one {G : Type*} [Group G]
    (h2 : ∀ x : G, x ^ 2 = 1) (a b : G) :
    b * a⁻¹ * b = a :=
  (ap_completion_eq_first_iff a b).mpr (h2 (b * a⁻¹))

/-- In ProSet / Socks over $(\mathbb{Z}/2\mathbb{Z})^6$, every pair of cards `(a, b)` completes
to `a` itself, making the arithmetic-progression variant degenerate on ProSet. -/
theorem proSetCard_ap_completion_eq_first (a b : ProSetCard) :
    b - a + b = a := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    b i - a i + b i = a i + 2 * (b i - a i) := by ring
    _ = a i + 0 * (b i - a i) := by rw [h2]
    _ = a i := by ring

/-- The C53T group $(\mathbb{Z}/5\mathbb{Z})^3$ has no non-zero elements of order 2. -/
theorem c53tCard_no_order_two (x : C53TCard) (hx : 2 • x = 0) :
    x = 0 := by
  ext i
  have hxi : (2 : ZMod 5) * x i = 0 := by
    have h := congr_fun hx i
    simpa [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] using h
  have hinv : (3 : ZMod 5) * 2 = 1 := by decide
  calc
    x i = 1 * x i := (one_mul (x i)).symm
    _ = ((3 : ZMod 5) * 2) * x i := by rw [hinv]
    _ = 3 * (2 * x i) := by rw [mul_assoc]
    _ = 3 * 0 := by rw [hxi]
    _ = 0 := mul_zero 3

/-- In the C53T group $(\mathbb{Z}/5\mathbb{Z})^3$, any two distinct cards `a ≠ b` complete to a
third card distinct from both `a` and `b`. -/
theorem c53tCard_ap_completion_ne {a b : C53TCard} (hab : a ≠ b) :
    b - a + b ≠ a ∧ b - a + b ≠ b := by
  refine ⟨?_, ?_⟩
  · intro hca
    have h2 : 2 • (b - a) = 0 := by
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply]
      have hi : b i - a i + b i = a i := congr_fun hca i
      have hsub : b i - a i + b i - a i = 0 := sub_eq_zero.mpr hi
      have hring : 2 • (b i - a i) = b i - a i + b i - a i := by
        rw [two_nsmul]
        ring
      rw [hring, hsub]
    have hba : b - a = 0 := c53tCard_no_order_two (b - a) h2
    exact hab (sub_eq_zero.mp hba).symm
  · intro hcb
    have hba : b - a = 0 := by
      ext i
      simp only [Pi.sub_apply, Pi.zero_apply]
      have hi : b i - a i + b i = b i := congr_fun hcb i
      exact add_right_cancel (hi.trans (zero_add (b i)).symm)
    exact hab (sub_eq_zero.mp hba).symm

/-- In $(\mathbb{Z}/4\mathbb{Z})^3$ (the group underlying EvenQuads), there exist triples of
pairwise distinct cards forming a valid arithmetic progression, while there also exist distinct
pairs `(a, b)` whose completion $b - a + b$ collides with `a`. -/
theorem zmod4_cube_ap_nontrivial_and_collides :
    (∃ a b c : Fin 3 → ZMod 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ IsAddAPTriple a b c) ∧
    (∃ a b : Fin 3 → ZMod 4, a ≠ b ∧ b - a + b = a) := by
  refine ⟨?_, ?_⟩
  · refine ⟨![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ?_, ?_, ?_, ?_⟩
    · intro h
      exact absurd (congr_fun h 0) (by decide)
    · intro h
      exact absurd (congr_fun h 0) (by decide)
    · intro h
      exact absurd (congr_fun h 0) (by decide)
    · rw [isAddAPTriple_iff]
      ext i
      fin_cases i <;> decide
  · refine ⟨![0, 0, 0], ![2, 0, 0], ?_, ?_⟩
    · intro h
      exact absurd (congr_fun h 0) (by decide)
    · ext i
      fin_cases i <;> decide

/-! ### Concrete C53T Arithmetic-Progression Example (`sec:ap`, Figure 7) -/

/-- The three C53T cards $(0, 3, 4)$, $(4, 4, 1)$, and $(3, 0, 3)$ in $(\mathbb{Z}/5\mathbb{Z})^3$
form an arithmetic-progression set. -/
theorem c53t_ap_figure_example :
    IsAddAPTriple (![0, 3, 4] : C53TCard) ![4, 4, 1] ![3, 0, 3] := by
  rw [isAddAPTriple_iff]
  ext i
  fin_cases i <;> decide

/-- Both consecutive differences in the C53T arithmetic-progression example equal $(4, 1, 2)$ in
$(\mathbb{Z}/5\mathbb{Z})^3$. -/
theorem c53t_ap_figure_example_diff :
    (![4, 4, 1] : C53TCard) - ![0, 3, 4] = ![4, 1, 2] ∧
    (![3, 0, 3] : C53TCard) - ![4, 4, 1] = ![4, 1, 2] := by
  constructor <;> (ext i; fin_cases i <;> decide)

/-! ### Order-3 Full $S_3$-Permutation Invariance (`sec:ap`) -/

/-- Cyclic shift invariance for arithmetic-progression triples of step order dividing 3: if
`(a, b, c)` is an arithmetic progression and $(b a^{-1})^3 = 1$, then `(b, c, a)` is also an
arithmetic progression. -/
theorem isAPTriple_cyclic_of_cube_eq_one {G : Type*} [Group G] {a b c : G}
    (h : IsAPTriple a b c) (h3 : (b * a⁻¹) ^ 3 = 1) :
    IsAPTriple b c a := by
  have hc : c = b * a⁻¹ * b := (isAPTriple_iff_eq_mul_inv_mul a b c).mp h
  rw [isAPTriple_iff] at h ⊢
  have hcube : (b * a⁻¹) * (b * a⁻¹) * (b * a⁻¹) = 1 := by
    simpa [pow_succ, mul_assoc] using h3
  have hinv : b * a⁻¹ * (a * b⁻¹) = 1 := by
    rw [mul_assoc, inv_mul_cancel_left, mul_inv_cancel]
  have hstep : b * a⁻¹ = a * b⁻¹ * (a * b⁻¹) := by
    calc
      b * a⁻¹ = b * a⁻¹ * 1 := (mul_one _).symm
      _ = b * a⁻¹ * (b * a⁻¹ * (a * b⁻¹)) := by rw [hinv]
      _ = b * a⁻¹ * (b * a⁻¹) * 1 * (a * b⁻¹) := by rw [mul_one, ← mul_assoc]
      _ = b * a⁻¹ * (b * a⁻¹) * (b * a⁻¹ * (a * b⁻¹)) * (a * b⁻¹) := by rw [hinv]
      _ = (b * a⁻¹ * (b * a⁻¹) * (b * a⁻¹)) * (a * b⁻¹) * (a * b⁻¹) := by simp only [mul_assoc]
      _ = a * b⁻¹ * (a * b⁻¹) := by rw [hcube, one_mul]
  calc
    c * b⁻¹ = b * a⁻¹ := h.symm
    _ = a * b⁻¹ * (a * b⁻¹) := hstep
    _ = a * (b * a⁻¹ * b)⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = a * c⁻¹ := by rw [← hc]

/-- If `(a, b, c)` is an arithmetic-progression triple and $(b a^{-1})^3 = 1$, then all six
permutations of `(a, b, c)` form arithmetic-progression triples. -/
theorem isAPTriple_all_perms_of_cube_eq_one {G : Type*} [Group G] {a b c : G}
    (h : IsAPTriple a b c) (h3 : (b * a⁻¹) ^ 3 = 1) :
    IsAPTriple a b c ∧ IsAPTriple a c b ∧ IsAPTriple b a c ∧
    IsAPTriple b c a ∧ IsAPTriple c a b ∧ IsAPTriple c b a := by
  have h_cba : IsAPTriple c b a := isAPTriple_symm h
  have h_bca : IsAPTriple b c a := isAPTriple_cyclic_of_cube_eq_one h h3
  have h_acb : IsAPTriple a c b := isAPTriple_symm h_bca
  have hcb3 : (c * b⁻¹) ^ 3 = 1 := by rwa [← (isAPTriple_iff a b c).mp h]
  have h_cab : IsAPTriple c a b := isAPTriple_cyclic_of_cube_eq_one h_bca hcb3
  exact ⟨h, h_acb, isAPTriple_symm h_cab, h_bca, h_cab, h_cba⟩

/-- If `(a, b, c)` is an arithmetic-progression triple in a group and $b a^{-1}$ has
order `3`, then all six permutations of `(a, b, c)` form arithmetic-progression triples. -/
theorem isAPTriple_all_perms_of_orderOf_three {G : Type*} [Group G] {a b c : G}
    (h : IsAPTriple a b c) (h3 : orderOf (b * a⁻¹) = 3) :
    IsAPTriple a b c ∧ IsAPTriple a c b ∧ IsAPTriple b a c ∧
    IsAPTriple b c a ∧ IsAPTriple c a b ∧ IsAPTriple c b a := by
  have hcube : (b * a⁻¹) ^ 3 = 1 := by rw [← h3]; exact pow_orderOf_eq_one (b * a⁻¹)
  exact isAPTriple_all_perms_of_cube_eq_one h hcube

/-! ### Single-Card Addition Cap-Set Property (`sec:good`) -/

/-- If a set-free table `S` contains no arithmetic-progression triples and a single card `x` is
added, then every arithmetic-progression triple in `insert x S` must include `x`. -/
theorem mem_of_not_hasAP_of_insert_hasAP {G : Type*} [Group G] [DecidableEq G]
    {S : Finset G} {x : G}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ IsAPTriple a b c)
    {a b c : G} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hc : c ∈ insert x S)
    (habc : IsAPTriple a b c) :
    a = x ∨ b = x ∨ c = x := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hax, hbx, hcx⟩
  exact hS a ((Finset.mem_insert.mp ha).resolve_left hax)
    b ((Finset.mem_insert.mp hb).resolve_left hbx)
    c ((Finset.mem_insert.mp hc).resolve_left hcx) habc

/-- Additive group version of `mem_of_not_hasAP_of_insert_hasAP`: adding a single card `x` to a
set-free table `S` forces every newly formed additive arithmetic-progression triple to contain
`x`. -/
theorem mem_of_not_hasAddAP_of_insert_hasAddAP {G : Type*} [AddGroup G] [DecidableEq G]
    {S : Finset G} {x : G}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ IsAddAPTriple a b c)
    {a b c : G} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hc : c ∈ insert x S)
    (habc : IsAddAPTriple a b c) :
    a = x ∨ b = x ∨ c = x := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hax, hbx, hcx⟩
  exact hS a ((Finset.mem_insert.mp ha).resolve_left hax)
    b ((Finset.mem_insert.mp hb).resolve_left hbx)
    c ((Finset.mem_insert.mp hc).resolve_left hcx) habc

end

end Papers.arxiv_2507_11235
