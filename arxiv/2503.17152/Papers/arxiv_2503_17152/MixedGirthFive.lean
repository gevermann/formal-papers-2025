module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Lydia Mirabel
   Mendoza-Cadena, "A Note on Mixed Cages of Girth 5", arXiv:2503.17152,
   https://arxiv.org/abs/2503.17152v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17152.EllipticSemiplane
public import Papers.arxiv_2503_17152.CirculantDigraph
public import PaperLib.Combinatorics.MixedGraph.MooreBound

import Mathlib.Tactic.LinearCombination

/-!
# Mixed Graphs of Girth 5 on Elliptic Semiplanes and Mixed Cage Upper Bounds

This module formalizes Section 3 (`\label{sec:family_girth_5}`, `arxiv.tex:129-236`) of
Araujo-Pardo and Mendoza-Cadena (`arXiv:2503.17152`):

1. **Partition of $G_q$ into $2(q + 1)$ parts of size $q - 1$ and inter-part matchings**
   (`arxiv.tex:203`):
   `SemiplanePart`, `semiplanePart`, part cardinality `2 * (q + 1)`, fiber cardinality `q - 1`,
   the partial-matching uniqueness property `eq_of_digon_of_same_part` across all parts, explicit
   matchings between $\mathcal{P}_y$ and $\mathcal{L}_b$ ($y \ne b$, sending $(x, y)$ to
   $[(y - b) / x, b]$), between $\mathcal{P}_y$ and $\mathcal{L}_\infty$, and between
   $\mathcal{L}_b$ and $\mathcal{P}_\infty$, and absence of edges between $\mathcal{L}_\infty$ and
   $\mathcal{P}_\infty$.
2. **Mixed graph family $H_q$ (`mixedSemiplaneGraph`)** (`arxiv.tex:131-201`):
   circulant arcs $((x, y), (x\xi^i, y))$ on $\mathcal{P}_y$, $(L_x, L_{x\xi^i})$ on
   $\mathcal{L}_\infty$, $([m, b], [m / \xi^i, b])$ on $\mathcal{L}_b$, and $(P_m, P_{m / \xi^i})$
   on $\mathcal{P}_\infty$ for jumps $i \in \{1, \dots, k\}$, `(k, q)`-mixed regularity, circulant
   part-subgraph correspondence with $\vec{C}_{q - 1}(1, \dots, k)$, and the concrete $q = 8, k = 1$
   instance $H_8$ over $\mathbb{F}_8$.
3. **Exact mixed girth $5$ of $H_q$** (`arxiv.tex:205-223`, Lemma 2):
   exclusion of mixed cycles of lengths $3$ and $4$ whenever `4 * k < q - 1`, explicit mixed
   $5$-cycle $((1, 0), [1, -1], (\xi^{-1}, \xi^{-1} - 1), (1, \xi^{-1} - 1), L_1)$ when `1 ≤ k`,
   and exact evaluation `(mixedSemiplaneGraph hξ hk).mixedGirth = 5` (contrasted with mixed girth
   $6$ at $k = 0$).
4. **$[k, q; 5]$-mixed regularity and mixed-cage order upper bounds** (`arxiv.tex:226-235`,
   Corollaries 3 and 4):
   equivalence `7 ≤ q ↔ 1 ≤ k` for prime powers $q$ with $q - 1 = 4k + R$ ($1 \le R \le 5$),
   `IsMixedRegularOfGirth k q 5` for $H_q$, upper bound `mixedCageOrder k q 5 ≤ 2 * q ^ 2 - 2`
   (and more generally `mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2` for `1 ≤ z ≤ k`), and two-sided
   enclosure `q ^ 2 + q + 4 * z + 1 ≤ mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2`
   (`ahmBound_and_two_mul_sq_sub_two_enclosure`, instantiated at $q = 8, z = 1$ in
   `ahmBound_and_two_mul_sq_sub_two_enclosure_eight`), together with the large-$z$ obstruction
   `not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z`.

## Main declarations

- `Papers.arxiv_2503_17152.SemiplanePart`, `Papers.arxiv_2503_17152.semiplanePart`,
  `Papers.arxiv_2503_17152.card_semiplanePart`,
  `Papers.arxiv_2503_17152.card_semiplanePart_fiber`,
  `Papers.arxiv_2503_17152.eq_of_digon_of_same_part`,
  `Papers.arxiv_2503_17152.existsUnique_line_adj_point_of_ne`,
  `Papers.arxiv_2503_17152.not_adj_inftyLine_inftyPoint`
- `Papers.arxiv_2503_17152.semiplaneArcCoord`,
  `Papers.arxiv_2503_17152.mixedSemiplaneGraph`,
  `Papers.arxiv_2503_17152.isMixedRegular_mixedSemiplaneGraph`,
  `Papers.arxiv_2503_17152.partCirculantEquiv`,
  `Papers.arxiv_2503_17152.partArc_iff_stdCirculantDigraph_adj`
- `Papers.arxiv_2503_17152.mixedEgirth_mixedSemiplaneGraph`,
  `Papers.arxiv_2503_17152.mixedGirth_mixedSemiplaneGraph`,
  `Papers.arxiv_2503_17152.mixedGirth_mixedSemiplaneGraph_of_seven_le`,
  `Papers.arxiv_2503_17152.mixedGirth_mixedSemiplaneGraph_zero`
- `Papers.arxiv_2503_17152.seven_le_iff_one_le_of_isPrimePow`,
  `Papers.arxiv_2503_17152.isMixedRegularOfGirth_mixedSemiplaneGraph`,
  `Papers.arxiv_2503_17152.isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le`,
  `Papers.arxiv_2503_17152.isMixedRegularOfGirth_mixedSemiplaneGraph_eight`,
  `Papers.arxiv_2503_17152.existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two`,
  `Papers.arxiv_2503_17152.mixedCageOrder_le_two_mul_sq_sub_two`,
  `Papers.arxiv_2503_17152.mixedCageOrder_le_two_mul_sq_sub_two_of_le`,
  `Papers.arxiv_2503_17152.ahmBound_and_two_mul_sq_sub_two_enclosure`,
  `Papers.arxiv_2503_17152.ahmBound_and_two_mul_sq_sub_two_enclosure_eight`,
  `Papers.arxiv_2503_17152.not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z`

## Source correspondence

- `\label{sec:family_girth_5}` (`arxiv.tex:129-236`):
  - `arxiv.tex:131-134` (construction of $H_q$): `semiplaneArcCoord`, `mixedSemiplaneGraph`,
    `isMixedRegular_mixedSemiplaneGraph`, `partCirculantEquiv`,
    `partArc_iff_stdCirculantDigraph_adj`.
  - `\label{fig:example_all_circulants_q8}` (`arxiv.tex:135-201`, example $H_8$):
    `isMixedRegularOfGirth_mixedSemiplaneGraph_eight`.
  - `arxiv.tex:203` (partition into $2(q + 1)$ parts of size $q - 1$ and matchings):
    `SemiplanePart`, `semiplanePart`, `card_semiplanePart`, `card_semiplanePart_fiber`,
    `eq_of_digon_of_same_part`, `existsUnique_line_adj_point_of_ne`,
    `adj_point_inftyLine_iff`, `adj_line_inftyPoint_iff`, `not_adj_inftyLine_inftyPoint`.
  - `arxiv.tex:205-223` (Lemma 2, $H_q$ has girth $5$):
    `mixedEgirth_mixedSemiplaneGraph`, `mixedGirth_mixedSemiplaneGraph`,
    `mixedGirth_mixedSemiplaneGraph_of_seven_le`.
  - `arxiv.tex:226-228` (Corollary 3, $H_q$ is a $[k, q; 5]$-mixed graph):
    `seven_le_iff_one_le_of_isPrimePow`, `isMixedRegularOfGirth_mixedSemiplaneGraph`,
    `isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le`,
    `mixedGirth_mixedSemiplaneGraph_zero`.
  - `arxiv.tex:230-235` (Corollary 4 and concluding two-sided cage-order comparison):
    `existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two`,
    `mixedCageOrder_le_two_mul_sq_sub_two`,
    `mixedCageOrder_le_two_mul_sq_sub_two_of_le`,
    `ahmBound_and_two_mul_sq_sub_two_enclosure`,
    `ahmBound_and_two_mul_sq_sub_two_enclosure_eight`,
    `not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z`.

## Formalization notes

- **Generalized AHM enclosure and omitted `1 ≤ z ≤ k` hypothesis (`arxiv.tex:76, 93, 235`)**:
  `ahmBound_and_two_mul_sq_sub_two_enclosure` formalizes the exact two-sided enclosure
  `q ^ 2 + q + 4 * z + 1 ≤ MixedGraph.mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2` using
  `MixedGraph.sq_add_add_four_mul_add_one_le_mixedCageOrder` (valid when `0 < z` and
  `4 * z ≤ q + 2`). In the abstract and introduction (`arxiv.tex:76, 93`), the condition on
  `z ≥ 1` is written as `q - 1 ≤ 4z + R` ($R \in \{1, \dots, 5\}$), and in the concluding
  comparison (`arxiv.tex:235`) the range `1 ≤ z ≤ k` on `z` (equivalently `4 * z < q - 1` for
  `q - 1 = 4 * k + R`) is left implicit: for large `z` (e.g. `q ^ 2 ≤ z`), no `[z, q; 5]`-mixed
  graph of order `2 * q ^ 2 - 2` exists
  (`not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z`), whereas for
  `z ∈ Finset.Icc 1 k` both `4 * z < q - 1` and `4 * z ≤ q + 2` hold simultaneously.
- **Standing hypotheses and minor prose typos**: Corollary 3 (`arxiv.tex:226-228`) inherits
  Section 3's standing hypothesis $q \ge 7$ (`arxiv.tex:131`), equivalently $k \ge 1$ as stated in
  Corollary 4 (`arxiv.tex:230-233`); for $k = 0$ ($q \in \{2, 3, 4, 5\}$), $H_q = G_q$ has girth $6$
  (`mixedGirth_mixedSemiplaneGraph_zero`). Prose typos in `arxiv.tex`: line 131 writes $q^2 - 1$
  nodes for $G_q$ instead of $2q^2 - 2$ (cf. Definition 1 and Corollary 4); Figure 1's caption
  writes $7 = 5 \times 1 + 2$ instead of $7 = 4 \times 1 + 3$; line 209 writes "at most 6" instead
  of "at least 6"; and line 222's explicit $5$-cycle uses $b = -m$ (e.g. $m = 1, b = -1$) so that
  $(1, 0)$ lies on $[m, b]$.
-/

public section

namespace Papers.arxiv_2503_17152

open Finset Function SimpleGraph TauCeti

/-! ### 1. Partition into $2(q + 1)$ Parts and Inter-Part Matchings -/

section PartitionAndMatchings

/-- Index type for the $2(q + 1)$ circulant parts of $G_q$: point parts $\mathcal{P}_y$, infinity
point part $\mathcal{P}_\infty$, line parts $\mathcal{L}_b$, and infinity line part
$\mathcal{L}_\infty$. -/
inductive SemiplanePart (F : Type*) where
  /-- Point part $\mathcal{P}_y = \{(x, y) \mid x \in F^\times\}$. -/
  | pointPart (y : F) : SemiplanePart F
  /-- Infinity point part $\mathcal{P}_\infty = \{P_m \mid m \in F^\times\}$. -/
  | inftyPointPart : SemiplanePart F
  /-- Line part $\mathcal{L}_b = \{[m, b] \mid m \in F^\times\}$. -/
  | linePart (b : F) : SemiplanePart F
  /-- Infinity line part $\mathcal{L}_\infty = \{L_x \mid x \in F^\times\}$. -/
  | inftyLinePart : SemiplanePart F

/-- Canonical decomposition equivalence `SemiplanePart F ≃ (F ⊕ Unit) ⊕ (F ⊕ Unit)`. -/
def semiplanePartSumEquiv (F : Type*) : SemiplanePart F ≃ (F ⊕ Unit) ⊕ (F ⊕ Unit) where
  toFun
    | .pointPart y => .inl (.inl y)
    | .inftyPointPart => .inl (.inr ())
    | .linePart b => .inr (.inl b)
    | .inftyLinePart => .inr (.inr ())
  invFun
    | .inl (.inl y) => .pointPart y
    | .inl (.inr ()) => .inftyPointPart
    | .inr (.inl b) => .linePart b
    | .inr (.inr ()) => .inftyLinePart
  left_inv P := by cases P <;> rfl
  right_inv s := by rcases s with (y | ⟨⟩) | (b | ⟨⟩) <;> rfl

/-- Decidable equality on `SemiplanePart F` when `[DecidableEq F]`. -/
instance instDecidableEqSemiplanePart {F : Type*} [DecidableEq F] :
    DecidableEq (SemiplanePart F) :=
  (semiplanePartSumEquiv F).injective.decidableEq

/-- Finite enumeration of `SemiplanePart F` when `[Fintype F]`. -/
instance instFintypeSemiplanePart {F : Type*} [Fintype F] : Fintype (SemiplanePart F) :=
  Fintype.ofEquiv ((F ⊕ Unit) ⊕ (F ⊕ Unit)) (semiplanePartSumEquiv F).symm

/-- Number of circulant parts of $G_q$: `2 * (Fintype.card F + 1)`. -/
@[simp]
theorem card_semiplanePart (F : Type*) [Fintype F] :
    Fintype.card (SemiplanePart F) = 2 * (Fintype.card F + 1) := by
  rw [Fintype.card_congr (semiplanePartSumEquiv F)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  ring

/-- Part index of a vertex in `SemiplaneCoord F`. -/
def coordPart {F : Type*} [Monoid F] : SemiplaneCoord F → SemiplanePart F
  | .point _ y => .pointPart y
  | .inftyPoint _ => .inftyPointPart
  | .line _ b => .linePart b
  | .inftyLine _ => .inftyLinePart

/-- Part index of a vertex of $G_q$ in `SemiplanePart F`. -/
def semiplanePart {F : Type*} [GroupWithZero F] (v : ellipticSemiplaneVerts F) : SemiplanePart F :=
  coordPart ((semiplaneCoordEquiv F).symm v)

@[simp]
theorem semiplanePart_coord {F : Type*} [GroupWithZero F] (c : SemiplaneCoord F) :
    semiplanePart (semiplaneCoordEquiv F c) = coordPart c := by
  unfold semiplanePart
  simp

/-- Multiplicative coordinate twist `SemiplaneCoord F → Fˣ` sending `(x, y)` and `L_x` to `x`, and
sending `[m, b]` and `P_m` to `m⁻¹`. -/
def unitTwist {F : Type*} [Monoid F] : SemiplaneCoord F → Fˣ
  | .point x _ => x
  | .inftyPoint m => m⁻¹
  | .line m _ => m⁻¹
  | .inftyLine x => x

/-- Multiplicative coordinate twist on vertices `ellipticSemiplaneVerts F`. -/
def unitTwistVert {F : Type*} [GroupWithZero F] (v : ellipticSemiplaneVerts F) : Fˣ :=
  unitTwist ((semiplaneCoordEquiv F).symm v)

@[simp]
theorem unitTwistVert_coord {F : Type*} [GroupWithZero F] (c : SemiplaneCoord F) :
    unitTwistVert (semiplaneCoordEquiv F c) = unitTwist c := by
  unfold unitTwistVert
  simp

/-- Reconstruct a `SemiplaneCoord F` from its `SemiplanePart F` and `unitTwist` value in `Fˣ`. -/
def coordOfPartTwist {F : Type*} [Monoid F] : SemiplanePart F → Fˣ → SemiplaneCoord F
  | .pointPart y, u => .point u y
  | .inftyPointPart, u => .inftyPoint u⁻¹
  | .linePart b, u => .line u⁻¹ b
  | .inftyLinePart, u => .inftyLine u

/-- Canonical bijection `SemiplaneCoord F ≃ SemiplanePart F × Fˣ` via `(coordPart, unitTwist)`. -/
def semiplaneCoordPartTwistEquiv (F : Type*) [Monoid F] :
    SemiplaneCoord F ≃ SemiplanePart F × Fˣ where
  toFun c := (coordPart c, unitTwist c)
  invFun pu := coordOfPartTwist pu.1 pu.2
  left_inv c := by unfold coordPart unitTwist coordOfPartTwist; cases c <;> simp
  right_inv := fun ⟨P, u⟩ ↦ by unfold coordPart unitTwist coordOfPartTwist; cases P <;> simp

/-- Canonical bijection `ellipticSemiplaneVerts F ≃ SemiplanePart F × Fˣ` via
`(semiplanePart, unitTwistVert)`. -/
def semiplaneVertPartTwistEquiv (F : Type*) [GroupWithZero F] :
    ellipticSemiplaneVerts F ≃ SemiplanePart F × Fˣ :=
  (semiplaneCoordEquiv F).symm.trans (semiplaneCoordPartTwistEquiv F)

@[simp]
theorem semiplaneVertPartTwistEquiv_fst {F : Type*} [GroupWithZero F]
    (v : ellipticSemiplaneVerts F) :
    (semiplaneVertPartTwistEquiv F v).1 = semiplanePart v := by
  rfl

@[simp]
theorem semiplaneVertPartTwistEquiv_snd {F : Type*} [GroupWithZero F]
    (v : ellipticSemiplaneVerts F) :
    (semiplaneVertPartTwistEquiv F v).2 = unitTwistVert v := by
  rfl

/-- Canonical bijection between any part fiber `{v // semiplanePart v = P}` and `Fˣ`. -/
def semiplanePartFiberEquiv {F : Type*} [GroupWithZero F] (P : SemiplanePart F) :
    {v : ellipticSemiplaneVerts F // semiplanePart v = P} ≃ Fˣ where
  toFun v := unitTwistVert v.1
  invFun u :=
    ⟨semiplaneCoordEquiv F (coordOfPartTwist P u), by
      rw [semiplanePart_coord]
      cases P <;> (unfold coordOfPartTwist coordPart; rfl)⟩
  left_inv := fun ⟨v, hv⟩ ↦ by
    obtain ⟨c, rfl⟩ := (semiplaneCoordEquiv F).surjective v
    simp only [semiplanePart_coord] at hv
    subst hv
    apply Subtype.ext
    dsimp only
    rw [unitTwistVert_coord]
    have hl := (semiplaneCoordPartTwistEquiv F).left_inv c
    unfold semiplaneCoordPartTwistEquiv at hl
    exact congrArg (semiplaneCoordEquiv F) hl
  right_inv u := by
    dsimp only
    rw [unitTwistVert_coord]
    cases P <;> (unfold coordOfPartTwist unitTwist; simp)

/-- Forward evaluation of `semiplanePartFiberEquiv P` as `unitTwistVert`. -/
@[simp]
theorem semiplanePartFiberEquiv_apply {F : Type*} [GroupWithZero F] (P : SemiplanePart F)
    (v : {v : ellipticSemiplaneVerts F // semiplanePart v = P}) :
    semiplanePartFiberEquiv P v = unitTwistVert v.1 := by
  rfl

/-- Inverse compatibility `unitTwistVert ((semiplanePartFiberEquiv P).symm u).1 = u`. -/
@[simp]
theorem unitTwistVert_semiplanePartFiberEquiv_symm {F : Type*} [GroupWithZero F]
    (P : SemiplanePart F) (u : Fˣ) :
    unitTwistVert ((semiplanePartFiberEquiv P).symm u).1 = u := by
  rw [← semiplanePartFiberEquiv_apply, Equiv.apply_symm_apply]

/-- Every part of `semiplanePart` contains `Fintype.card F - 1` vertices. -/
theorem card_semiplanePart_fiber {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : SemiplanePart F) :
    Fintype.card {v : ellipticSemiplaneVerts F // semiplanePart v = P} = Fintype.card F - 1 := by
  rw [Fintype.card_congr (semiplanePartFiberEquiv P), Fintype.card_units]

private def isPointPart {F : Type*} : SemiplanePart F → Bool
  | .pointPart _ => true
  | .inftyPointPart => true
  | .linePart _ => false
  | .inftyLinePart => false

private def isPointVertex {F : Type*} [GroupWithZero F] (v : ellipticSemiplaneVerts F) : Bool :=
  isPointPart (semiplanePart v)

private lemma isPointVertex_eq_not_of_digon {F : Type*} [Field F]
    {u v : ellipticSemiplaneVerts F} (h : (ellipticSemiplaneGraph F).Adj u v) :
    isPointVertex v = !isPointVertex u := by
  obtain ⟨cu, rfl⟩ := (semiplaneCoordEquiv F).surjective u
  obtain ⟨cv, rfl⟩ := (semiplaneCoordEquiv F).surjective v
  rw [ellipticSemiplaneGraph_adj_coord] at h
  unfold isPointVertex
  rw [semiplanePart_coord, semiplanePart_coord]
  unfold coordPart isPointPart
  cases cu <;> cases cv <;> simp at h ⊢

/-- **Inter-part partial matching**: in $G_q$, each vertex `u` has at most one neighbor in any
single part `P : SemiplanePart F`. -/
theorem eq_of_digon_of_same_part {F : Type*} [Field F] {u v₁ v₂ : ellipticSemiplaneVerts F}
    (h₁ : (ellipticSemiplaneGraph F).Adj u v₁) (h₂ : (ellipticSemiplaneGraph F).Adj u v₂)
    (hp : semiplanePart v₁ = semiplanePart v₂) :
    v₁ = v₂ := by
  obtain ⟨cu, rfl⟩ := (semiplaneCoordEquiv F).surjective u
  obtain ⟨c₁, rfl⟩ := (semiplaneCoordEquiv F).surjective v₁
  obtain ⟨c₂, rfl⟩ := (semiplaneCoordEquiv F).surjective v₂
  rw [ellipticSemiplaneGraph_adj_coord] at h₁ h₂
  simp only [semiplanePart_coord] at hp
  unfold coordPart at hp
  apply congrArg (semiplaneCoordEquiv F)
  cases cu <;> cases c₁ <;> cases c₂ <;>
    simp only [SemiplanePart.pointPart.injEq, SemiplanePart.linePart.injEq,
      reduceCtorEq] at hp h₁ h₂
  · subst hp
    congr 1
    apply Units.ext
    have heq : _ = _ := h₁.symm.trans h₂
    exact mul_right_cancel₀ (Units.ne_zero _) (add_right_cancel heq)
  · subst h₁ h₂; rfl
  · subst hp h₁ h₂; rfl
  · subst hp
    congr 1
    apply Units.ext
    have heq : _ = _ := h₁.symm.trans h₂
    exact mul_left_cancel₀ (Units.ne_zero _) (add_right_cancel heq)
  · subst h₁ h₂; rfl
  · subst hp h₁ h₂; rfl

private lemma unitTwistVert_div_eq_of_digon_same_parts {F : Type*} [Field F]
    {u₁ w₁ u₂ w₂ : ellipticSemiplaneVerts F}
    (h₁ : (ellipticSemiplaneGraph F).Adj u₁ w₁)
    (h₂ : (ellipticSemiplaneGraph F).Adj u₂ w₂)
    (hu : semiplanePart u₁ = semiplanePart u₂) (hw : semiplanePart w₁ = semiplanePart w₂) :
    unitTwistVert u₁ / unitTwistVert w₁ = unitTwistVert u₂ / unitTwistVert w₂ := by
  obtain ⟨cu₁, rfl⟩ := (semiplaneCoordEquiv F).surjective u₁
  obtain ⟨cw₁, rfl⟩ := (semiplaneCoordEquiv F).surjective w₁
  obtain ⟨cu₂, rfl⟩ := (semiplaneCoordEquiv F).surjective u₂
  obtain ⟨cw₂, rfl⟩ := (semiplaneCoordEquiv F).surjective w₂
  rw [ellipticSemiplaneGraph_adj_coord] at h₁ h₂
  simp only [semiplanePart_coord, unitTwistVert_coord] at hu hw ⊢
  cases cu₁ <;> cases cu₂ <;>
    (unfold coordPart at hu
     simp only [SemiplanePart.pointPart.injEq, SemiplanePart.linePart.injEq, reduceCtorEq] at hu)
  all_goals
    cases cw₁ <;> cases cw₂ <;>
      (unfold coordPart at hw
       simp only [SemiplanePart.pointPart.injEq, SemiplanePart.linePart.injEq,
         reduceCtorEq] at hw h₁ h₂)
  · subst hu hw
    unfold unitTwist; dsimp only
    apply Units.ext
    simp only [div_inv_eq_mul, Units.val_mul]
    linear_combination -h₁ + h₂
  · subst hu h₁ h₂
    unfold unitTwist; simp
  · subst hw h₁ h₂
    unfold unitTwist; simp
  · subst hu hw
    unfold unitTwist; dsimp only
    simp only [div_eq_mul_inv, ← mul_inv_rev]
    congr 1
    apply Units.ext
    simp only [Units.val_mul]
    linear_combination -h₁ + h₂
  · subst hu h₁ h₂
    unfold unitTwist; simp
  · subst hw h₁ h₂
    unfold unitTwist; simp

/-- Explicit matching between $\mathcal{P}_y$ and $\mathcal{L}_b$ when `y ≠ b`: for each `x : Fˣ`,
`(x, y)` is adjacent in $G_q$ to a unique line `[m, b]` in $\mathcal{L}_b$, namely
`m = (y - b) / x`. -/
theorem existsUnique_line_adj_point_of_ne {F : Type*} [Field F] {y b : F} (hyb : y ≠ b)
    (x : Fˣ) :
    ∃! m : Fˣ,
      (ellipticSemiplaneGraph F).Adj (semiplaneCoordEquiv F (.point x y))
        (semiplaneCoordEquiv F (.line m b)) ∧
        m.val = (y - b) / x.val := by
  have hyb0 : y - b ≠ 0 := sub_ne_zero.mpr hyb
  let m₀ : Fˣ := Units.mk0 (y - b) hyb0 / x
  refine ⟨m₀, ⟨?_, ?_⟩, ?_⟩
  · rw [ellipticSemiplaneGraph_adj_coord]
    simp [m₀, div_eq_mul_inv]
  · simp [m₀, div_eq_mul_inv]
  · rintro m ⟨hadj, -⟩
    rw [ellipticSemiplaneGraph_adj_coord] at hadj
    apply Units.ext
    simp only [m₀, Units.val_div_eq_div_val, Units.val_mk0]
    rw [eq_div_iff (Units.ne_zero x)]
    linear_combination -hadj

/-- Matching between $\mathcal{P}_y$ and $\mathcal{L}_\infty$: `(x, y)` is adjacent to $L_{x'}$ iff
`x = x'`. -/
@[simp]
theorem adj_point_inftyLine_iff {F : Type*} [Field F] (x x' : Fˣ) (y : F) :
    (ellipticSemiplaneGraph F).Adj (semiplaneCoordEquiv F (.point x y))
      (semiplaneCoordEquiv F (.inftyLine x')) ↔ x = x' := by
  rw [ellipticSemiplaneGraph_adj_coord]

/-- Matching between $\mathcal{L}_b$ and $\mathcal{P}_\infty$: `[m, b]` is adjacent to $P_{m'}$ iff
`m = m'`. -/
@[simp]
theorem adj_line_inftyPoint_iff {F : Type*} [Field F] (m m' : Fˣ) (b : F) :
    (ellipticSemiplaneGraph F).Adj (semiplaneCoordEquiv F (.line m b))
      (semiplaneCoordEquiv F (.inftyPoint m')) ↔ m = m' := by
  rw [ellipticSemiplaneGraph_adj_coord]

/-- Parts $\mathcal{L}_\infty$ and $\mathcal{P}_\infty$ share no edge in $G_q$. -/
theorem not_adj_inftyLine_inftyPoint {F : Type*} [Field F] (x m : Fˣ) :
    ¬ (ellipticSemiplaneGraph F).Adj (semiplaneCoordEquiv F (.inftyLine x))
      (semiplaneCoordEquiv F (.inftyPoint m)) := by
  rw [ellipticSemiplaneGraph_adj_coord]
  exact not_false

end PartitionAndMatchings

/-! ### 2. Construction of the Mixed Graph Family $H_q$ -/

section MixedSemiplaneConstruction

/-- Oriented circulant arc relation on `SemiplaneCoord F` with primitive element `ξ` and jump bound
`k`: adds `((x, y), (x * ξ ^ i, y))` on $\mathcal{P}_y$, `(L_x, L_{x * ξ ^ i})` on
$\mathcal{L}_\infty$, `([m, b], [m / ξ ^ i, b])` on $\mathcal{L}_b$, and `(P_m, P_{m / ξ ^ i})` on
$\mathcal{P}_\infty$ for `i ∈ Finset.Icc 1 k`. -/
@[expose]
def semiplaneArcCoord {F : Type*} [Field F] (ξ : Fˣ) (k : ℕ) :
    SemiplaneCoord F → SemiplaneCoord F → Prop
  | .point x y, .point x' y' => y' = y ∧ ∃ i ∈ Finset.Icc 1 k, x' = x * ξ ^ i
  | .inftyLine x, .inftyLine x' => ∃ i ∈ Finset.Icc 1 k, x' = x * ξ ^ i
  | .line m b, .line m' b' => b' = b ∧ ∃ i ∈ Finset.Icc 1 k, m' = m / ξ ^ i
  | .inftyPoint m, .inftyPoint m' => ∃ i ∈ Finset.Icc 1 k, m' = m / ξ ^ i
  | _, _ => False

/-- Decidable `semiplaneArcCoord` relation when `[DecidableEq F]`. -/
instance instDecidableSemiplaneArcCoord {F : Type*} [Field F] [DecidableEq F] (ξ : Fˣ) (k : ℕ)
    (c₁ c₂ : SemiplaneCoord F) : Decidable (semiplaneArcCoord ξ k c₁ c₂) := by
  cases c₁ <;> cases c₂ <;> dsimp only [semiplaneArcCoord] <;> infer_instance

private lemma eq_div_iff_inv_eq_inv_mul {G : Type*} [CommGroup G] (m m' g : G) :
    m' = m / g ↔ m'⁻¹ = m⁻¹ * g := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    rw [div_eq_mul_inv, mul_inv, inv_inv]
  · simpa [div_eq_mul_inv, mul_inv, mul_comm] using congrArg Inv.inv h

private lemma semiplaneArcCoord_iff_part_and_unitTwist {F : Type*} [Field F] (ξ : Fˣ) (k : ℕ)
    (c₁ c₂ : SemiplaneCoord F) :
    semiplaneArcCoord ξ k c₁ c₂ ↔
      coordPart c₁ = coordPart c₂ ∧ ∃ i ∈ Finset.Icc 1 k, unitTwist c₂ = unitTwist c₁ * ξ ^ i := by
  unfold semiplaneArcCoord coordPart unitTwist
  cases c₁ <;> cases c₂ <;> simp [eq_comm, eq_div_iff_inv_eq_inv_mul]

private lemma pow_ne_one_of_pos_of_lt {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {s : ℕ} (hs0 : 0 < s) (hslt : s < Fintype.card F - 1) :
    ξ ^ s ≠ 1 := by
  intro h1
  have hord : orderOf ξ = Fintype.card F - 1 := isPrimitiveElement_iff_orderOf.mp hξ
  have hdvd : Fintype.card F - 1 ∣ s := hord ▸ orderOf_dvd_of_pow_eq_one h1
  exact absurd (Nat.le_of_dvd hs0 hdvd) (not_le.mpr hslt)

private lemma semiplaneArcCoord_asymm {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1)
    {c₁ c₂ : SemiplaneCoord F} (h₁₂ : semiplaneArcCoord ξ k c₁ c₂) :
    ¬ semiplaneArcCoord ξ k c₂ c₁ := by
  intro h₂₁
  obtain ⟨-, i, hi, hti⟩ := (semiplaneArcCoord_iff_part_and_unitTwist ξ k c₁ c₂).mp h₁₂
  obtain ⟨-, j, hj, htj⟩ := (semiplaneArcCoord_iff_part_and_unitTwist ξ k c₂ c₁).mp h₂₁
  rw [Finset.mem_Icc] at hi hj
  have hmul : unitTwist c₁ * ξ ^ (i + j) = unitTwist c₁ * 1 := by
    rw [pow_add, ← mul_assoc, ← hti, ← htj, mul_one]
  have h1 : ξ ^ (i + j) = 1 := mul_left_cancel hmul
  exact pow_ne_one_of_pos_of_lt hξ (by omega) (by omega) h1

/-- The mixed graph $H_q$ obtained from the elliptic semiplane graph $G_q$ by adding consecutive
circulant jumps `{1, ..., k}` with respect to a primitive element `ξ : Fˣ` (`2 * k < q - 1`). -/
def mixedSemiplaneGraph {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1) :
    MixedGraph (ellipticSemiplaneVerts F) where
  digon := ellipticSemiplaneGraph F
  arc u v :=
    semiplaneArcCoord ξ k ((semiplaneCoordEquiv F).symm u) ((semiplaneCoordEquiv F).symm v)
  arc_asymm _ _ h := semiplaneArcCoord_asymm hξ hk h
  disjoint_digon_arc u v hd ha := by
    have hp : semiplanePart u = semiplanePart v :=
      ((semiplaneArcCoord_iff_part_and_unitTwist ξ k _ _).mp ha).1
    have hpar := isPointVertex_eq_not_of_digon hd
    unfold isPointVertex at hpar
    rw [hp] at hpar
    cases hb : isPointPart (semiplanePart v) <;> rw [hb] at hpar <;> contradiction

@[simp]
theorem mixedSemiplaneGraph_digon {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1) :
    (mixedSemiplaneGraph hξ hk).digon = ellipticSemiplaneGraph F := by
  rfl

theorem mixedSemiplaneGraph_arc_coord {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1)
    (u v : ellipticSemiplaneVerts F) :
    (mixedSemiplaneGraph hξ hk).arc u v ↔
      semiplaneArcCoord ξ k ((semiplaneCoordEquiv F).symm u)
        ((semiplaneCoordEquiv F).symm v) := by
  rfl

/-- Decidable arc relation on `mixedSemiplaneGraph hξ hk` when `[DecidableEq F]`. -/
instance instDecidableRelMixedSemiplaneGraphArc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ξ : Fˣ} (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1) :
    DecidableRel (mixedSemiplaneGraph hξ hk).arc :=
  fun u v ↦ decidable_of_iff' _ (mixedSemiplaneGraph_arc_coord hξ hk u v)

/-- Decidable digon relation on `mixedSemiplaneGraph hξ hk` when `[DecidableEq F]`. -/
instance instDecidableRelMixedSemiplaneGraphDigon {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ξ : Fˣ} (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1) :
    DecidableRel (mixedSemiplaneGraph hξ hk).digon.Adj :=
  fun u v ↦ decidable_of_iff' ((ellipticSemiplaneGraph F).Adj u v)
    (by rw [mixedSemiplaneGraph_digon])

private lemma mixedSemiplaneGraph_arc_iff {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1)
    (u v : ellipticSemiplaneVerts F) :
    (mixedSemiplaneGraph hξ hk).arc u v ↔
      semiplanePart u = semiplanePart v ∧
        ∃ i ∈ Finset.Icc 1 k, unitTwistVert v = unitTwistVert u * ξ ^ i := by
  unfold mixedSemiplaneGraph semiplanePart unitTwistVert
  exact semiplaneArcCoord_iff_part_and_unitTwist ξ k ((semiplaneCoordEquiv F).symm u)
    ((semiplaneCoordEquiv F).symm v)

/-- Canonical bijection `ZMod (q - 1) ≃ {v // semiplanePart v = P}` parameterizing each part `P`
of $H_q$ as a circulant digraph on `ZMod (q - 1)`. -/
noncomputable def partCirculantEquiv {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) (P : SemiplanePart F) :
    ZMod (Fintype.card F - 1) ≃ {v : ellipticSemiplaneVerts F // semiplanePart v = P} :=
  (zmodEquivUnits hξ).trans (semiplanePartFiberEquiv P).symm

/-- On every part `P : SemiplanePart F`, the arcs of `mixedSemiplaneGraph hξ hk` correspond under
`partCirculantEquiv hξ P` to the circulant digraph $\vec{C}_{q - 1}(1, \dots, k)$. -/
theorem partArc_iff_stdCirculantDigraph_adj {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1) (P : SemiplanePart F)
    (a b : ZMod (Fintype.card F - 1)) :
    (mixedSemiplaneGraph hξ hk).arc (partCirculantEquiv hξ P a).1
      (partCirculantEquiv hξ P b).1 ↔
      (stdCirculantDigraph (Fintype.card F - 1) k).Adj a b := by
  have : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  rw [mixedSemiplaneGraph_arc_iff, stdCirculantDigraph_adj]
  have hp : semiplanePart (partCirculantEquiv hξ P a).1 =
      semiplanePart (partCirculantEquiv hξ P b).1 := by
    rw [(partCirculantEquiv hξ P a).2, (partCirculantEquiv hξ P b).2]
  have hta : ∀ x : ZMod (Fintype.card F - 1),
      unitTwistVert (partCirculantEquiv hξ P x).1 = zmodEquivUnits hξ x := fun x ↦ by
    unfold partCirculantEquiv
    rw [Equiv.trans_apply, unitTwistVert_semiplanePartFiberEquiv_symm]
  rw [hta a, hta b]
  simp only [hp, true_and, Finset.mem_Icc]
  refine ⟨fun ⟨i, ⟨hi1, hik⟩, hmul⟩ ↦ ?_, fun ⟨i, ⟨hi1, hik⟩, hadd⟩ ↦ ?_⟩
  · refine ⟨i, ⟨hi1, hik⟩, ?_⟩
    apply (zmodEquivUnits hξ).injective
    rw [zmodEquivUnits_add, hmul, zmodEquivUnits_natCast hξ (by omega)]
  · refine ⟨i, ⟨hi1, hik⟩, ?_⟩
    rw [hadd, zmodEquivUnits_add, zmodEquivUnits_natCast hξ (by omega)]

/-- Every `mixedSemiplaneGraph hξ hk` (`2 * k < q - 1`) is `(k, q)`-mixed regular: every vertex has
in-arc degree `k`, out-arc degree `k`, and undirected digon degree `Fintype.card F`. -/
theorem isMixedRegular_mixedSemiplaneGraph {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ξ : Fˣ} (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1) :
    (mixedSemiplaneGraph hξ hk).IsMixedRegular k (Fintype.card F) := by
  let H := mixedSemiplaneGraph hξ hk
  have hord : orderOf ξ = Fintype.card F - 1 := isPrimitiveElement_iff_orderOf.mp hξ
  have hinj_pow : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k, ξ ^ i = ξ ^ j → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_Icc] at hi hj
    exact pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (by rw [hord]; omega))
      (Set.mem_Iio.mpr (by rw [hord]; omega)) hij
  rw [MixedGraph.isMixedRegular_iff]
  intro v
  refine ⟨?_, ?_, ?_⟩
  · rw [MixedGraph.inArcDegree_def]
    let f : ℕ → ellipticSemiplaneVerts F := fun i ↦
      (semiplaneVertPartTwistEquiv F).symm (semiplanePart v, unitTwistVert v * (ξ ^ i)⁻¹)
    have hset : Finset.univ.filter (fun u ↦ H.arc u v) = (Finset.Icc 1 k).image f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, H,
        mixedSemiplaneGraph_arc_iff]
      refine ⟨fun ⟨hp, i, hi, htu⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, hu⟩ ↦ ?_⟩
      · apply (semiplaneVertPartTwistEquiv F).injective
        simp only [f, Equiv.apply_symm_apply]
        refine Prod.ext hp.symm ?_
        rw [semiplaneVertPartTwistEquiv_snd, htu, mul_assoc, mul_inv_cancel, mul_one]
      · subst hu
        have hsymm := (semiplaneVertPartTwistEquiv F).apply_symm_apply
          (semiplanePart v, unitTwistVert v * (ξ ^ i)⁻¹)
        have hp : semiplanePart (f i) = semiplanePart v := by
          rw [← semiplaneVertPartTwistEquiv_fst]; exact congrArg Prod.fst hsymm
        have ht : unitTwistVert (f i) = unitTwistVert v * (ξ ^ i)⁻¹ := by
          rw [← semiplaneVertPartTwistEquiv_snd]; exact congrArg Prod.snd hsymm
        exact ⟨hp, i, hi, by rw [ht, mul_assoc, inv_mul_cancel, mul_one]⟩
    rw [hset, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hprod := congrArg Prod.snd (congrArg (semiplaneVertPartTwistEquiv F) hij)
      simp only [f, Equiv.apply_symm_apply] at hprod
      exact hinj_pow i hi j hj (inv_inj.mp (mul_left_cancel hprod))
  · rw [MixedGraph.outArcDegree_def]
    let f : ℕ → ellipticSemiplaneVerts F := fun i ↦
      (semiplaneVertPartTwistEquiv F).symm (semiplanePart v, unitTwistVert v * ξ ^ i)
    have hset : Finset.univ.filter (H.arc v) = (Finset.Icc 1 k).image f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, H,
        mixedSemiplaneGraph_arc_iff]
      refine ⟨fun ⟨hp, i, hi, htu⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, hu⟩ ↦ ?_⟩
      · apply (semiplaneVertPartTwistEquiv F).injective
        simp only [f, Equiv.apply_symm_apply]
        exact Prod.ext
          (by rw [semiplaneVertPartTwistEquiv_fst]; exact hp)
          (by rw [semiplaneVertPartTwistEquiv_snd]; exact htu.symm)
      · subst hu
        have hsymm := (semiplaneVertPartTwistEquiv F).apply_symm_apply
          (semiplanePart v, unitTwistVert v * ξ ^ i)
        have hp : semiplanePart (f i) = semiplanePart v := by
          rw [← semiplaneVertPartTwistEquiv_fst]; exact congrArg Prod.fst hsymm
        have ht : unitTwistVert (f i) = unitTwistVert v * ξ ^ i := by
          rw [← semiplaneVertPartTwistEquiv_snd]; exact congrArg Prod.snd hsymm
        exact ⟨hp.symm, i, hi, ht⟩
    rw [hset, Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hprod := congrArg Prod.snd (congrArg (semiplaneVertPartTwistEquiv F) hij)
      simp only [f, Equiv.apply_symm_apply] at hprod
      exact hinj_pow i hi j hj (mul_left_cancel hprod)
  · rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborSet_eq_degree]
    have hset : H.digon.neighborSet v = (ellipticSemiplaneGraph F).neighborSet v := by
      rw [mixedSemiplaneGraph_digon]
    let eqv : H.digon.neighborSet v ≃ (ellipticSemiplaneGraph F).neighborSet v :=
      hset ▸ Equiv.refl _
    rw [Fintype.card_congr eqv, SimpleGraph.card_neighborSet_eq_degree]
    exact isRegularOfDegree_ellipticSemiplaneGraph F v

end MixedSemiplaneConstruction

/-! ### 3. Mixed Girth 5 of $H_q$ (Lemma 2) -/

section MixedGirthFive

private lemma unpack_arrowWalk_three {V : Type*} {Q : V → V → Type*} {u w : V}
    (p : ArrowWalk Q u w) (h : p.length = 3) :
    ∃ (a b : V) (e₁ : Q u a) (e₂ : Q a b) (e₃ : Q b w),
      p = ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil u) e₁) e₂) e₃ := by
  let _ : Quiver V := ⟨Q⟩
  cases p with
  | nil => simp [ArrowWalk.length] at h
  | @cons b _ q e₃ =>
    cases q with
    | nil => simp [ArrowWalk.length] at h
    | @cons a _ r e₂ =>
      cases r with
      | nil => simp [ArrowWalk.length] at h
      | @cons z _ s e₁ =>
        cases s with
        | nil => exact ⟨a, b, e₁, e₂, e₃, rfl⟩
        | @cons _ _ t _ =>
          change t.length + 4 = 3 at h
          omega

private lemma unpack_arrowWalk_four {V : Type*} {Q : V → V → Type*} {u w : V}
    (p : ArrowWalk Q u w) (h : p.length = 4) :
    ∃ (a b d : V) (e₁ : Q u a) (e₂ : Q a b) (e₃ : Q b d) (e₄ : Q d w),
      p = ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil u) e₁) e₂) e₃) e₄ := by
  let _ : Quiver V := ⟨Q⟩
  cases p with
  | nil => simp [ArrowWalk.length] at h
  | @cons d _ q e₄ =>
    cases q with
    | nil => simp [ArrowWalk.length] at h
    | @cons b _ r e₃ =>
      cases r with
      | nil => simp [ArrowWalk.length] at h
      | @cons a _ s e₂ =>
        cases s with
        | nil => simp [ArrowWalk.length] at h
        | @cons z _ t e₁ =>
          cases t with
          | nil => exact ⟨a, b, d, e₁, e₂, e₃, e₄, rfl⟩
          | @cons _ _ t' _ =>
            change t'.length + 5 = 4 at h
            omega

private lemma isPointVertex_eq_of_arc {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    {hξ : IsPrimitiveElement ξ} {k : ℕ} {hk : 2 * k < Fintype.card F - 1}
    {u v : ellipticSemiplaneVerts F} (ha : (mixedSemiplaneGraph hξ hk).arc u v) :
    isPointVertex v = isPointVertex u := by
  have hp := ((mixedSemiplaneGraph_arc_iff hξ hk u v).mp ha).1
  unfold isPointVertex
  rw [hp]

private lemma not_two_digon_one_arc {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    {hξ : IsPrimitiveElement ξ} {k : ℕ} {hk : 2 * k < Fintype.card F - 1}
    {a b c : ellipticSemiplaneVerts F} (hca : c ≠ a)
    (hd₁ : (ellipticSemiplaneGraph F).Adj a b) (hd₂ : (ellipticSemiplaneGraph F).Adj b c)
    (ha : (mixedSemiplaneGraph hξ hk).arc c a) : False := by
  have hp : semiplanePart c = semiplanePart a := ((mixedSemiplaneGraph_arc_iff hξ hk c a).mp ha).1
  exact hca (eq_of_digon_of_same_part hd₂ hd₁.symm hp)

private lemma not_two_adj_digon_two_arc {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    {hξ : IsPrimitiveElement ξ} {k : ℕ} {hk : 2 * k < Fintype.card F - 1}
    {a b c d : ellipticSemiplaneVerts F} (hbd : b ≠ d)
    (hd₁ : (ellipticSemiplaneGraph F).Adj a b)
    (ha₁ : (mixedSemiplaneGraph hξ hk).arc b c)
    (ha₂ : (mixedSemiplaneGraph hξ hk).arc c d)
    (hd₂ : (ellipticSemiplaneGraph F).Adj d a) : False := by
  have hp₁ : semiplanePart b = semiplanePart c := ((mixedSemiplaneGraph_arc_iff hξ hk b c).mp ha₁).1
  have hp₂ : semiplanePart c = semiplanePart d := ((mixedSemiplaneGraph_arc_iff hξ hk c d).mp ha₂).1
  exact hbd (eq_of_digon_of_same_part hd₁ hd₂.symm (hp₁.trans hp₂))

private lemma not_alt_arc_digon {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    {hξ : IsPrimitiveElement ξ} {k : ℕ} {hk : 2 * k < Fintype.card F - 1}
    {a b c d : ellipticSemiplaneVerts F}
    (ha₁ : (mixedSemiplaneGraph hξ hk).arc a b)
    (hd₁ : (ellipticSemiplaneGraph F).Adj b c)
    (ha₂ : (mixedSemiplaneGraph hξ hk).arc c d)
    (hd₂ : (ellipticSemiplaneGraph F).Adj d a) : False := by
  obtain ⟨hp₁, i, hi, htb⟩ := (mixedSemiplaneGraph_arc_iff hξ hk a b).mp ha₁
  obtain ⟨hp₂, j, hj, htd⟩ := (mixedSemiplaneGraph_arc_iff hξ hk c d).mp ha₂
  rw [Finset.mem_Icc] at hi hj
  have hrat := unitTwistVert_div_eq_of_digon_same_parts hd₁ hd₂.symm hp₁.symm hp₂
  rw [htb, htd, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev] at hrat
  have hcancel1 : ξ ^ i * (unitTwistVert c)⁻¹ = (ξ ^ j)⁻¹ * (unitTwistVert c)⁻¹ := by
    apply mul_left_cancel (a := unitTwistVert a)
    simpa only [mul_assoc] using hrat
  have hcancel2 : ξ ^ i = (ξ ^ j)⁻¹ := mul_right_cancel hcancel1
  have h1 : ξ ^ (i + j) = 1 := by rw [pow_add, hcancel2, inv_mul_cancel]
  exact pow_ne_one_of_pos_of_lt hξ (by omega) (by omega) h1

private lemma not_mixedCycle_length_three {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    {hξ : IsPrimitiveElement ξ} {k : ℕ} {hk : 2 * k < Fintype.card F - 1}
    (hk4 : 4 * k < Fintype.card F - 1) {v₀ : ellipticSemiplaneVerts F}
    (c : ArrowWalk (mixedSemiplaneGraph hξ hk).toDigraph.AdjHom v₀ v₀)
    (hc : (mixedSemiplaneGraph hξ hk).IsMixedCycle c) (hlen : c.length = 3) : False := by
  obtain ⟨v₁, v₂, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩, rfl⟩ := unpack_arrowWalk_three c hlen
  have hnodup : ([v₁, v₂, v₀] : List (ellipticSemiplaneVerts F)).Nodup :=
    ((ArrowWalk.isCycle_def _).mp hc.isCycle).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
    List.nodup_nil, and_true] at hnodup
  obtain ⟨⟨hv₁₂, hv₁₀⟩, hv₂₀⟩ := hnodup
  rcases e₁ with hd₁ | ha₁ <;> rcases e₂ with hd₂ | ha₂ <;> rcases e₃ with hd₃ | ha₃
  · rw [mixedSemiplaneGraph_digon] at hd₁ hd₂ hd₃
    have p₁ := isPointVertex_eq_not_of_digon hd₁
    have p₂ := isPointVertex_eq_not_of_digon hd₂
    have p₃ := isPointVertex_eq_not_of_digon hd₃
    cases hb : isPointVertex v₀ <;> simp_all
  · rw [mixedSemiplaneGraph_digon] at hd₁ hd₂
    exact not_two_digon_one_arc hv₂₀ hd₁ hd₂ ha₃
  · rw [mixedSemiplaneGraph_digon] at hd₁ hd₃
    exact not_two_digon_one_arc hv₁₂ hd₃ hd₁ ha₂
  · rw [mixedSemiplaneGraph_digon] at hd₁
    have p₁ := isPointVertex_eq_not_of_digon hd₁
    have p₂ := isPointVertex_eq_of_arc ha₂
    have p₃ := isPointVertex_eq_of_arc ha₃
    cases hb : isPointVertex v₀ <;> simp_all
  · rw [mixedSemiplaneGraph_digon] at hd₂ hd₃
    exact not_two_digon_one_arc (Ne.symm hv₁₀) hd₂ hd₃ ha₁
  · rw [mixedSemiplaneGraph_digon] at hd₂
    have p₁ := isPointVertex_eq_of_arc ha₁
    have p₂ := isPointVertex_eq_not_of_digon hd₂
    have p₃ := isPointVertex_eq_of_arc ha₃
    cases hb : isPointVertex v₀ <;> simp_all
  · rw [mixedSemiplaneGraph_digon] at hd₃
    have p₁ := isPointVertex_eq_of_arc ha₁
    have p₂ := isPointVertex_eq_of_arc ha₂
    have p₃ := isPointVertex_eq_not_of_digon hd₃
    cases hb : isPointVertex v₀ <;> simp_all
  · obtain ⟨-, i₁, hi₁, ht₁⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₀ v₁).mp ha₁
    obtain ⟨-, i₂, hi₂, ht₂⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₁ v₂).mp ha₂
    obtain ⟨-, i₃, hi₃, ht₃⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₂ v₀).mp ha₃
    rw [Finset.mem_Icc] at hi₁ hi₂ hi₃
    have hmul : unitTwistVert v₀ * ξ ^ (i₁ + i₂ + i₃) = unitTwistVert v₀ * 1 := by
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← ht₁, ← ht₂, ← ht₃, mul_one]
    exact pow_ne_one_of_pos_of_lt hξ (by omega) (by omega) (mul_left_cancel hmul)

private lemma not_mixedCycle_length_four {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    {hξ : IsPrimitiveElement ξ} {k : ℕ} {hk : 2 * k < Fintype.card F - 1}
    (hk4 : 4 * k < Fintype.card F - 1) {v₀ : ellipticSemiplaneVerts F}
    (c : ArrowWalk (mixedSemiplaneGraph hξ hk).toDigraph.AdjHom v₀ v₀)
    (hc : (mixedSemiplaneGraph hξ hk).IsMixedCycle c) (hlen : c.length = 4) : False := by
  obtain ⟨v₁, v₂, v₃, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩, ⟨e₄⟩, rfl⟩ := unpack_arrowWalk_four c hlen
  have hnodup : ([v₁, v₂, v₃, v₀] : List (ellipticSemiplaneVerts F)).Nodup :=
    ((ArrowWalk.isCycle_def _).mp hc.isCycle).2
  have hnodup' := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
    List.nodup_nil, and_true] at hnodup'
  obtain ⟨⟨hv₁₂, hv₁₃, hv₁₀⟩, ⟨hv₂₃, hv₂₀⟩, hv₃₀⟩ := hnodup'
  rcases e₁ with hd₁ | ha₁ <;> rcases e₂ with hd₂ | ha₂ <;>
    rcases e₃ with hd₃ | ha₃ <;> rcases e₄ with hd₄ | ha₄ <;>
    try rw [mixedSemiplaneGraph_digon] at *
  · let w : (ellipticSemiplaneGraph F).Walk v₀ v₀ :=
      .cons hd₁ (.cons hd₂ (.cons hd₃ (.cons hd₄ .nil)))
    have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by rw [SimpleGraph.Walk.isPath_def]; exact hnodup, by have : w.length = 4 := rfl; omega⟩
    have heg := hw.egirth_le_length
    rw [egirth_ellipticSemiplaneGraph F] at heg
    change (6 : ℕ∞) ≤ (4 : ℕ) at heg
    exact absurd (Nat.cast_le.mp heg) (by decide)
  · have p₁ := isPointVertex_eq_not_of_digon hd₁
    have p₂ := isPointVertex_eq_not_of_digon hd₂
    have p₃ := isPointVertex_eq_not_of_digon hd₃
    have p₄ := isPointVertex_eq_of_arc ha₄
    cases hb : isPointVertex v₀ <;> simp_all
  · have p₁ := isPointVertex_eq_not_of_digon hd₁
    have p₂ := isPointVertex_eq_not_of_digon hd₂
    have p₃ := isPointVertex_eq_of_arc ha₃
    have p₄ := isPointVertex_eq_not_of_digon hd₄
    cases hb : isPointVertex v₀ <;> simp_all
  · exact not_two_adj_digon_two_arc hv₂₀ hd₂ ha₃ ha₄ hd₁
  · have p₁ := isPointVertex_eq_not_of_digon hd₁
    have p₂ := isPointVertex_eq_of_arc ha₂
    have p₃ := isPointVertex_eq_not_of_digon hd₃
    have p₄ := isPointVertex_eq_not_of_digon hd₄
    cases hb : isPointVertex v₀ <;> simp_all
  · exact not_alt_arc_digon ha₂ hd₃ ha₄ hd₁
  · exact not_two_adj_digon_two_arc hv₁₃ hd₁ ha₂ ha₃ hd₄
  · have p₁ := isPointVertex_eq_not_of_digon hd₁
    have p₂ := isPointVertex_eq_of_arc ha₂
    have p₃ := isPointVertex_eq_of_arc ha₃
    have p₄ := isPointVertex_eq_of_arc ha₄
    cases hb : isPointVertex v₀ <;> simp_all
  · have p₁ := isPointVertex_eq_of_arc ha₁
    have p₂ := isPointVertex_eq_not_of_digon hd₂
    have p₃ := isPointVertex_eq_not_of_digon hd₃
    have p₄ := isPointVertex_eq_not_of_digon hd₄
    cases hb : isPointVertex v₀ <;> simp_all
  · exact not_two_adj_digon_two_arc (Ne.symm hv₁₃) hd₃ ha₄ ha₁ hd₂
  · exact not_alt_arc_digon ha₁ hd₂ ha₃ hd₄
  · have p₁ := isPointVertex_eq_of_arc ha₁
    have p₂ := isPointVertex_eq_not_of_digon hd₂
    have p₃ := isPointVertex_eq_of_arc ha₃
    have p₄ := isPointVertex_eq_of_arc ha₄
    cases hb : isPointVertex v₀ <;> simp_all
  · exact not_two_adj_digon_two_arc (Ne.symm hv₂₀) hd₄ ha₁ ha₂ hd₃
  · have p₁ := isPointVertex_eq_of_arc ha₁
    have p₂ := isPointVertex_eq_of_arc ha₂
    have p₃ := isPointVertex_eq_not_of_digon hd₃
    have p₄ := isPointVertex_eq_of_arc ha₄
    cases hb : isPointVertex v₀ <;> simp_all
  · have p₁ := isPointVertex_eq_of_arc ha₁
    have p₂ := isPointVertex_eq_of_arc ha₂
    have p₃ := isPointVertex_eq_of_arc ha₃
    have p₄ := isPointVertex_eq_not_of_digon hd₄
    cases hb : isPointVertex v₀ <;> simp_all
  · obtain ⟨-, i₁, hi₁, ht₁⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₀ v₁).mp ha₁
    obtain ⟨-, i₂, hi₂, ht₂⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₁ v₂).mp ha₂
    obtain ⟨-, i₃, hi₃, ht₃⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₂ v₃).mp ha₃
    obtain ⟨-, i₄, hi₄, ht₄⟩ := (mixedSemiplaneGraph_arc_iff hξ hk v₃ v₀).mp ha₄
    rw [Finset.mem_Icc] at hi₁ hi₂ hi₃ hi₄
    have hmul : unitTwistVert v₀ * ξ ^ (i₁ + i₂ + i₃ + i₄) = unitTwistVert v₀ * 1 := by
      rw [pow_add, pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← ht₁, ← ht₂, ← ht₃, ← ht₄, mul_one]
    exact pow_ne_one_of_pos_of_lt hξ (by omega) (by omega) (mul_left_cancel hmul)

/-- Lower bound `5 ≤ (mixedSemiplaneGraph hξ hk).mixedEgirth` whenever `4 * k < q - 1`. -/
theorem five_le_mixedEgirth_mixedSemiplaneGraph {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk : 2 * k < Fintype.card F - 1)
    (hk4 : 4 * k < Fintype.card F - 1) :
    5 ≤ (mixedSemiplaneGraph hξ hk).mixedEgirth := by
  rw [MixedGraph.le_mixedEgirth_iff]
  intro v₀ c hc
  have h3 : 3 ≤ c.length :=
    ((MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length).mp hc).2
  by_contra! hlt
  have hlt5 : c.length < 5 := Nat.cast_lt.mp hlt
  interval_cases hlen : c.length
  · exact not_mixedCycle_length_three hk4 c hc hlen
  · exact not_mixedCycle_length_four hk4 c hc hlen

/-- When `1 ≤ k` and `4 * k < q - 1`, `mixedSemiplaneGraph hξ hk` has extended mixed girth `5`,
attained by the mixed $5$-cycle `((1, 0), [1, -1], (ξ⁻¹, ξ⁻¹ - 1), (1, ξ⁻¹ - 1), L_1)`. -/
theorem mixedEgirth_mixedSemiplaneGraph {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k < Fintype.card F - 1)
    (hk4 : 4 * k < Fintype.card F - 1) :
    (mixedSemiplaneGraph hξ hk).mixedEgirth = 5 := by
  let H := mixedSemiplaneGraph hξ hk
  refine le_antisymm ?_ (five_le_mixedEgirth_mixedSemiplaneGraph hξ hk hk4)
  have hξ_ne_one : ξ ≠ 1 := pow_ne_one_of_pos_of_lt hξ zero_lt_one (by omega) |> fun h h1 ↦
    h (by rw [pow_one, h1])
  have hinv_ne_one : ξ⁻¹ ≠ 1 := inv_ne_one.mpr hξ_ne_one
  have hy'_ne : ξ⁻¹.val - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun hval ↦ hinv_ne_one (Units.ext hval))
  let y' : F := ξ⁻¹.val - 1
  let u₀ := semiplaneCoordEquiv F (.point 1 0)
  let u₁ := semiplaneCoordEquiv F (.line 1 (-1))
  let u₂ := semiplaneCoordEquiv F (.point ξ⁻¹ y')
  let u₃ := semiplaneCoordEquiv F (.point 1 y')
  let u₄ := semiplaneCoordEquiv F (.inftyLine 1)
  have e₀₁ : H.toDigraph.Adj u₀ u₁ := .inl (by
    dsimp only [H]; rw [mixedSemiplaneGraph_digon, ellipticSemiplaneGraph_adj_coord]; simp)
  have e₁₂ : H.toDigraph.Adj u₁ u₂ := .inl (by
    dsimp only [H]; rw [mixedSemiplaneGraph_digon, ellipticSemiplaneGraph_adj_coord]
    simp only [Units.val_one, one_mul, y']; ring)
  have e₂₃ : H.toDigraph.Adj u₂ u₃ := .inr (by
    rw [mixedSemiplaneGraph_arc_iff]
    refine ⟨by dsimp only [u₂, u₃]; rw [semiplanePart_coord, semiplanePart_coord]; rfl,
      1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩, ?_⟩
    dsimp only [u₂, u₃]
    rw [unitTwistVert_coord, unitTwistVert_coord]
    unfold unitTwist
    simp)
  have e₃₄ : H.toDigraph.Adj u₃ u₄ := .inl (by
    dsimp only [H]; rw [mixedSemiplaneGraph_digon, ellipticSemiplaneGraph_adj_coord])
  have e₄₀ : H.toDigraph.Adj u₄ u₀ := .inl (by
    dsimp only [H]; rw [mixedSemiplaneGraph_digon, ellipticSemiplaneGraph_adj_coord])
  let w : ArrowWalk H.toDigraph.AdjHom u₀ u₀ :=
    ((((ArrowWalk.nil u₀).cons ⟨e₀₁⟩).cons ⟨e₁₂⟩).cons ⟨e₂₃⟩).cons ⟨e₃₄⟩ |>.cons ⟨e₄₀⟩
  have hlen : w.length = 5 := rfl
  have hw : H.IsMixedCycle w := by
    rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length, ArrowWalk.isCycle_def, hlen]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    change ([u₁, u₂, u₃, u₄, u₀] : List (ellipticSemiplaneVerts F)).Nodup
    have h23 : u₂ ≠ u₃ := fun h ↦
      hinv_ne_one (SemiplaneCoord.point.inj ((semiplaneCoordEquiv F).injective h)).1
    have h20 : u₂ ≠ u₀ := fun h ↦
      hinv_ne_one (SemiplaneCoord.point.inj ((semiplaneCoordEquiv F).injective h)).1
    have h30 : u₃ ≠ u₀ := fun h ↦
      hy'_ne (SemiplaneCoord.point.inj ((semiplaneCoordEquiv F).injective h)).2
    simp [u₀, u₁, u₂, u₃, u₄, h23, h20, h30, EmbeddingLike.apply_eq_iff_eq]
  exact hw.mixedEgirth_le_length

/-- **Mixed girth of $H_q$**: when `1 ≤ k` and `4 * k < Fintype.card F - 1`,
`(mixedSemiplaneGraph hξ hk).mixedGirth = 5`. -/
theorem mixedGirth_mixedSemiplaneGraph {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k < Fintype.card F - 1)
    (hk4 : 4 * k < Fintype.card F - 1) :
    (mixedSemiplaneGraph hξ hk).mixedGirth = 5 :=
  (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by decide : (5 : ℕ) ≠ 0)).mpr
    (mixedEgirth_mixedSemiplaneGraph hξ hk1 hk hk4)

/-- Contrast at `k = 0`: when no circulant arcs are added, `mixedSemiplaneGraph hξ hk` coincides
with `MixedGraph.ofSimpleGraph (ellipticSemiplaneGraph F)` and has mixed girth `6`. -/
theorem mixedGirth_mixedSemiplaneGraph_zero {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) (hk : 2 * 0 < Fintype.card F - 1) :
    (mixedSemiplaneGraph hξ hk).mixedGirth = 6 := by
  have heq : mixedSemiplaneGraph hξ hk = MixedGraph.ofSimpleGraph (ellipticSemiplaneGraph F) :=
    MixedGraph.ext (by unfold mixedSemiplaneGraph; rfl)
      (by funext u v; simp [mixedSemiplaneGraph_arc_iff])
  rw [heq, MixedGraph.mixedGirth_ofSimpleGraph, girth_ellipticSemiplaneGraph]

end MixedGirthFive

/-! ### 4. $[k, q; 5]$-Mixed Regularity and Mixed Cage Order Bounds (Corollaries 3 & 4) -/

section CorollariesAndCageBounds

/-- When `7 ≤ q`, `R ∈ Finset.Icc 1 5`, and `q - 1 = 4 * k + R`, both `1 ≤ k` and `4 * k < q - 1`
hold automatically. -/
theorem one_le_and_four_mul_lt_of_seven_le {q k R : ℕ} (hq7 : 7 ≤ q) (hR : R ∈ Finset.Icc 1 5)
    (hqr : q - 1 = 4 * k + R) :
    1 ≤ k ∧ 4 * k < q - 1 := by
  rw [Finset.mem_Icc] at hR
  omega

/-- For any prime power `q` satisfying `q - 1 = 4 * k + R` with `R ∈ Finset.Icc 1 5`, Section 3's
standing bound `7 ≤ q` is equivalent to `1 ≤ k` (since `6` is not a prime power). -/
theorem seven_le_iff_one_le_of_isPrimePow {q k R : ℕ} (hq : IsPrimePow q)
    (hR : R ∈ Finset.Icc 1 5) (hqr : q - 1 = 4 * k + R) :
    7 ≤ q ↔ 1 ≤ k := by
  refine ⟨fun h7 ↦ (one_le_and_four_mul_lt_of_seven_le h7 hR hqr).1, fun hk1 ↦ ?_⟩
  rw [Finset.mem_Icc] at hR
  have hq0 : q ≠ 0 := hq.ne_zero
  have h6 : 6 ≤ q := by omega
  by_contra! hlt
  have hq6 : q = 6 := by omega
  subst hq6
  exact absurd hq (by decide : ¬ IsPrimePow 6)

private lemma isMixedRegularOfGirth_congr_deg {V : Type*} [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {z r₁ r₂ g : ℕ}
    (h : X.IsMixedRegularOfGirth z r₁ g) (hr : r₁ = r₂) :
    X.IsMixedRegularOfGirth z r₂ g :=
  hr ▸ h

/-- Mixed girth `5` of $H_q$ under Section 3's standing hypotheses `7 ≤ Fintype.card F` and
`Fintype.card F - 1 = 4 * k + R` with `R ∈ Finset.Icc 1 5`. -/
theorem mixedGirth_mixedSemiplaneGraph_of_seven_le {F : Type*} [Field F] [Fintype F] {ξ : Fˣ}
    (hξ : IsPrimitiveElement ξ) {k R : ℕ} (hq7 : 7 ≤ Fintype.card F)
    (hR : R ∈ Finset.Icc 1 5) (hqr : Fintype.card F - 1 = 4 * k + R) :
    (mixedSemiplaneGraph (k := k) hξ (by
      have := one_le_and_four_mul_lt_of_seven_le hq7 hR hqr
      omega)).mixedGirth = 5 := by
  obtain ⟨hk1, hk4⟩ := one_le_and_four_mul_lt_of_seven_le hq7 hR hqr
  exact mixedGirth_mixedSemiplaneGraph hξ hk1 (by omega) hk4

/-- `[k, q; 5]`-mixed regularity of $H_q$ whenever `1 ≤ k` and `4 * k < Fintype.card F - 1`. -/
theorem isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ξ : Fˣ} (hξ : IsPrimitiveElement ξ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk4 : 4 * k < Fintype.card F - 1) :
    (mixedSemiplaneGraph (k := k) hξ (by omega)).IsMixedRegularOfGirth k (Fintype.card F) 5 :=
  MixedGraph.isMixedRegularOfGirth_iff.mpr
    ⟨isMixedRegular_mixedSemiplaneGraph hξ (by omega),
      mixedGirth_mixedSemiplaneGraph hξ hk1 (by omega) hk4⟩

/-- `[k, q; 5]`-mixed regularity of $H_q$ under Section 3's standing hypotheses
`7 ≤ Fintype.card F`, `R ∈ Finset.Icc 1 5`, and `Fintype.card F - 1 = 4 * k + R`. -/
theorem isMixedRegularOfGirth_mixedSemiplaneGraph {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ξ : Fˣ} (hξ : IsPrimitiveElement ξ) {k R : ℕ}
    (hq7 : 7 ≤ Fintype.card F) (hR : R ∈ Finset.Icc 1 5)
    (hqr : Fintype.card F - 1 = 4 * k + R) :
    (mixedSemiplaneGraph (k := k) hξ (by
      have := one_le_and_four_mul_lt_of_seven_le hq7 hR hqr
      omega)).IsMixedRegularOfGirth k (Fintype.card F) 5 := by
  obtain ⟨hk1, hk4⟩ := one_le_and_four_mul_lt_of_seven_le hq7 hR hqr
  exact isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le hξ hk1 hk4

/-- Concrete $q = 8, k = 1$ specialization ($H_8$ over `GaloisField 2 3`, $8 - 1 = 4 \cdot 1 + 3$):
there exists a `[1, 8; 5]`-mixed graph of order `126` built as `mixedSemiplaneGraph` over
`GaloisField 2 3`. -/
theorem isMixedRegularOfGirth_mixedSemiplaneGraph_eight :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let _ : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
    ∃ (ξ : (GaloisField 2 3)ˣ) (hξ : IsPrimitiveElement ξ)
      (hk : 2 * 1 < Fintype.card (GaloisField 2 3) - 1),
      (mixedSemiplaneGraph hξ hk).IsMixedRegularOfGirth 1 8 5 ∧
        Fintype.card (ellipticSemiplaneVerts (GaloisField 2 3)) = 126 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let _ : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveElement (GaloisField 2 3)
  have hk : 2 * 1 < Fintype.card (GaloisField 2 3) - 1 := by omega
  refine ⟨ξ, hξ, hk, ?_, ?_⟩
  · have hreg := isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le hξ (k := 1) le_rfl (by omega)
    exact isMixedRegularOfGirth_congr_deg hreg hcard
  · rw [card_ellipticSemiplaneVerts_eq_two_mul_sq_sub_two, hcard]
    norm_num

/-- Existence of a `[z, q; 5]`-mixed graph of order `2 * q ^ 2 - 2` whenever `q` is a prime power,
`1 ≤ z`, and `4 * z < q - 1`. -/
theorem existsMixedRegularGirthOfOrder_five_of_four_mul_lt {q z : ℕ} (hq : IsPrimePow q)
    (hz1 : 1 ≤ z) (hz4 : 4 * z < q - 1) :
    MixedGraph.ExistsMixedRegularGirthOfOrder z q 5 (2 * q ^ 2 - 2) := by
  obtain ⟨p, e, hp, he, hpq⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  let _ : DecidableEq (GaloisField p e) := Classical.decEq (GaloisField p e)
  have hcard : Fintype.card (GaloisField p e) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne', hpq]
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveElement (GaloisField p e)
  have hreg :=
    isMixedRegularOfGirth_mixedSemiplaneGraph_of_one_le hξ hz1 (by rw [hcard]; exact hz4)
  have hreg_q := isMixedRegularOfGirth_congr_deg hreg hcard
  have hex := MixedGraph.ExistsMixedRegularGirthOfOrder.of_fintype hreg_q
  rwa [card_ellipticSemiplaneVerts_eq_two_mul_sq_sub_two, hcard] at hex

/-- Existence of a `[k, q; 5]`-mixed graph of order `2 * q ^ 2 - 2` for any prime power `q` and
positive integer `k` satisfying `q - 1 = 4 * k + R` with `R ∈ Finset.Icc 1 5`. -/
theorem existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two {q k R : ℕ} (hq : IsPrimePow q)
    (hk : 0 < k) (hR : R ∈ Finset.Icc 1 5) (hqr : q - 1 = 4 * k + R) :
    MixedGraph.ExistsMixedRegularGirthOfOrder k q 5 (2 * q ^ 2 - 2) := by
  rw [Finset.mem_Icc] at hR
  exact existsMixedRegularGirthOfOrder_five_of_four_mul_lt hq hk (by omega)

/-- **Upper bound on $n[k, q; 5]$**: for any prime power `q` and positive integer `k` satisfying
`q - 1 = 4 * k + R` with `R ∈ Finset.Icc 1 5`, `MixedGraph.mixedCageOrder k q 5 ≤ 2 * q ^ 2 - 2`. -/
theorem mixedCageOrder_le_two_mul_sq_sub_two {q k R : ℕ} (hq : IsPrimePow q) (hk : 0 < k)
    (hR : R ∈ Finset.Icc 1 5) (hqr : q - 1 = 4 * k + R) :
    MixedGraph.mixedCageOrder k q 5 ≤ 2 * q ^ 2 - 2 :=
  MixedGraph.mixedCageOrder_le (existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two hq hk hR hqr)

/-- General jump-parameter upper bound: for any prime power `q`, `R ∈ Finset.Icc 1 5`,
`q - 1 = 4 * k + R`, and `z ∈ Finset.Icc 1 k`,
`MixedGraph.mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2`. -/
theorem mixedCageOrder_le_two_mul_sq_sub_two_of_le {q k R z : ℕ} (hq : IsPrimePow q)
    (hR : R ∈ Finset.Icc 1 5) (hqr : q - 1 = 4 * k + R) (hz : z ∈ Finset.Icc 1 k) :
    MixedGraph.mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2 := by
  rw [Finset.mem_Icc] at hR hz
  exact MixedGraph.mixedCageOrder_le
    (existsMixedRegularGirthOfOrder_five_of_four_mul_lt hq hz.1 (by omega))

/-- **Two-sided enclosure for $n[z, q; 5]$**: for any prime power `q`, `R ∈ Finset.Icc 1 5`,
`q - 1 = 4 * k + R`, and `z ∈ Finset.Icc 1 k` (in particular `z = 1`, the published AHM bound),
`q ^ 2 + q + 4 * z + 1 ≤ MixedGraph.mixedCageOrder z q 5` and
`MixedGraph.mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2`. -/
theorem ahmBound_and_two_mul_sq_sub_two_enclosure {q k R z : ℕ} (hq : IsPrimePow q)
    (hR : R ∈ Finset.Icc 1 5) (hqr : q - 1 = 4 * k + R) (hz : z ∈ Finset.Icc 1 k) :
    q ^ 2 + q + 4 * z + 1 ≤ MixedGraph.mixedCageOrder z q 5 ∧
      MixedGraph.mixedCageOrder z q 5 ≤ 2 * q ^ 2 - 2 := by
  have hz' := Finset.mem_Icc.mp hz
  have hR' := Finset.mem_Icc.mp hR
  have hex : MixedGraph.ExistsMixedRegularGirthOfOrder z q 5 (2 * q ^ 2 - 2) :=
    existsMixedRegularGirthOfOrder_five_of_four_mul_lt hq hz'.1 (by omega)
  exact ⟨MixedGraph.sq_add_add_four_mul_add_one_le_mixedCageOrder hz'.1 (by omega)
    ⟨2 * q ^ 2 - 2, hex⟩, MixedGraph.mixedCageOrder_le hex⟩

/-- Concrete non-vacuity instantiation of `ahmBound_and_two_mul_sq_sub_two_enclosure` at
`q = 8, k = 1, R = 3, z = 1`: `77 ≤ MixedGraph.mixedCageOrder 1 8 5 ≤ 126`. -/
theorem ahmBound_and_two_mul_sq_sub_two_enclosure_eight :
    77 ≤ MixedGraph.mixedCageOrder 1 8 5 ∧ MixedGraph.mixedCageOrder 1 8 5 ≤ 126 := by
  have hq : IsPrimePow 8 := by decide
  have h := ahmBound_and_two_mul_sq_sub_two_enclosure (q := 8) (k := 1) (R := 3) (z := 1)
    hq (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- Obstruction for large `z`: when `1 ≤ q` and `q ^ 2 ≤ z`, no `[z, q; 5]`-mixed graph of order
`2 * q ^ 2 - 2` exists, showing why `1 ≤ z ≤ k` / `4 * z < q - 1` is required in
`arxiv.tex:76, 93, 235`. -/
theorem not_existsMixedRegularGirthOfOrder_five_two_mul_sq_sub_two_of_large_z {q z : ℕ}
    (hq : 1 ≤ q) (hz : q ^ 2 ≤ z) :
    ¬ MixedGraph.ExistsMixedRegularGirthOfOrder z q 5 (2 * q ^ 2 - 2) := by
  intro hex
  obtain ⟨hn, X, _, _, hX⟩ := MixedGraph.existsMixedRegularGirthOfOrder_iff.mp hex
  have : Nonempty (Fin (2 * q ^ 2 - 2)) := ⟨⟨0, hn⟩⟩
  have hcard := hX.isMixedRegular.card_ge_add_two_mul_add_one
  rw [Fintype.card_fin] at hcard
  omega

end CorollariesAndCageBounds

end Papers.arxiv_2503_17152
