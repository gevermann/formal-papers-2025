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

public import PaperLib.Combinatorics.Configuration.EllipticSemiplane
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.MixedGraph.MixedCage

/-!
# Projective Plane $PG(2; q)$ and Type-$L$ Elliptic Semiplane Graph $G_q$

This module formalizes the incidence-geometric constructions in Section 2
(`\label{sec:preliminaries}`, `arxiv.tex:101-121`) of Araujo-Pardo and Mendoza-Cadena
(`arXiv:2503.17152`):

1. **Projective plane $PG(2; q)$ and its incidence graph $G_{(2, q)}$** (`arxiv.tex:101-112`):
   affine points $(x, y)$, slope infinity points $P_i$, and the infinity point $P_\infty$
   (`PG2Point`); non-vertical lines $[m, b]$, vertical lines $L_i$, and the infinity line $L_\infty$
   (`PG2Line`); point-line incidence (`PG2Incident`); explicit incidence isomorphism
   `pg2IsoProjectivization` with `ℙ F (Fin 3 → F)`; `Configuration.ProjectivePlane` structure;
   $(q + 1)$-incidence counts; and the Levi incidence graph `projectivePlaneGraph` ($G_{(2, q)}$) of
   order $2q^2 + 2q + 2$, degree $q + 1$, diameter $3$, and girth $6$ attaining the Moore bound as a
   $[0, q + 1; 6]$-mixed cage (and failing $[0, q; 6]$-mixed cage regularity).
2. **Type-$L$ elliptic semiplane incidence graph $G_q$** (`arxiv.tex:113-121`, Definition 1):
   vertex subsets $\mathcal{L}_b$, $\mathcal{P}_y$, $\mathcal{L}_\infty$, and $\mathcal{P}_\infty$,
   their union `ellipticSemiplaneVerts` and equality with deleting $L_0$ (with all points on $L_0$)
   and $P_0$ (with all lines through $P_0$), the induced simple graph `ellipticSemiplaneGraph`
   ($G_q$), canonical graph isomorphism `ellipticSemiplaneGraphIsoCanonical` with
   `Configuration.ellipticSemiplaneGraph (PG2Point F) (PG2Line F) (.vertical 0) (.slopeInfty 0)`,
   explicit coordinate equivalence `semiplaneCoordEquiv`, vertex order
   $2(q - 1)(q + 1) = 2q^2 - 2$, $q$-regularity, and exact girth $6$.

## Main declarations

- `Papers.arxiv_2503_17152.PG2Point`, `Papers.arxiv_2503_17152.PG2Line`,
  `Papers.arxiv_2503_17152.PG2Incident`, `Papers.arxiv_2503_17152.pg2IsoProjectivization`,
  `Papers.arxiv_2503_17152.projectivePlaneGraph`,
  `Papers.arxiv_2503_17152.card_projectivePlaneGraph_verts`,
  `Papers.arxiv_2503_17152.diam_projectivePlaneGraph`,
  `Papers.arxiv_2503_17152.girth_projectivePlaneGraph`,
  `Papers.arxiv_2503_17152.isMixedCage_projectivePlaneGraph`,
  `Papers.arxiv_2503_17152.not_isMixedCage_projectivePlaneGraph_zero_card`
- `Papers.arxiv_2503_17152.lineSet`, `Papers.arxiv_2503_17152.pointSet`,
  `Papers.arxiv_2503_17152.inftyLineSet`, `Papers.arxiv_2503_17152.inftyPointSet`,
  `Papers.arxiv_2503_17152.ellipticSemiplaneVerts`,
  `Papers.arxiv_2503_17152.ellipticSemiplaneVerts_eq_compl_deleted`,
  `Papers.arxiv_2503_17152.ellipticSemiplaneGraph`,
  `Papers.arxiv_2503_17152.slopeInfty_zero_notMem_vertical_zero`,
  `Papers.arxiv_2503_17152.ellipticSemiplaneGraphIsoCanonical`,
  `Papers.arxiv_2503_17152.SemiplaneCoord`, `Papers.arxiv_2503_17152.semiplaneCoordEquiv`,
  `Papers.arxiv_2503_17152.card_ellipticSemiplaneVerts`,
  `Papers.arxiv_2503_17152.card_ellipticSemiplaneVerts_eq_two_mul_sq_sub_two`,
  `Papers.arxiv_2503_17152.isRegularOfDegree_ellipticSemiplaneGraph`,
  `Papers.arxiv_2503_17152.girth_ellipticSemiplaneGraph`

## Source correspondence

- `\label{sec:preliminaries}` (`arxiv.tex:101-121`):
  - `arxiv.tex:101-112` (projective plane $PG(2; q)$ and $G_{(2, q)}$): `PG2Point`, `PG2Line`,
    `PG2Incident`, `pointCount_pg2Line`, `lineCount_pg2Point`, `projectivePlaneGraph`,
    `card_projectivePlaneGraph_verts`, `isRegularOfDegree_projectivePlaneGraph`,
    `diam_projectivePlaneGraph`, `girth_projectivePlaneGraph`,
    `isMixedCage_projectivePlaneGraph`, `not_isMixedCage_projectivePlaneGraph_zero_card`.
  - `arxiv.tex:113-121` (Definition 1, graph $G_q$): `lineSet`, `pointSet`, `inftyLineSet`,
    `inftyPointSet`, `ellipticSemiplaneVerts`, `ellipticSemiplaneVerts_eq_compl_deleted`,
    `ellipticSemiplaneGraph`, `slopeInfty_zero_notMem_vertical_zero`,
    `ellipticSemiplaneGraphIsoCanonical`, `card_ellipticSemiplaneVerts`,
    `card_ellipticSemiplaneVerts_eq_two_mul_sq_sub_two`,
    `isRegularOfDegree_ellipticSemiplaneGraph`, `girth_ellipticSemiplaneGraph`.

## Formalization notes

- In `arxiv.tex:111`, $G_{(2, q)}$ is referred to as a $[0, q; 6]$-mixed cage rather than a
  $[0, q + 1; 6]$-mixed cage; `isMixedCage_projectivePlaneGraph` proves the $[0, q + 1; 6]$-cage
  property and `not_isMixedCage_projectivePlaneGraph_zero_card` records that it is not a
  $[0, q; 6]$-mixed cage.
-/

public section

namespace Papers.arxiv_2503_17152

open Configuration Finset Function SimpleGraph
open scoped LinearAlgebra.Projectivization

/-! ### 1. Projective Plane $PG(2; q)$ and Incidence Graph $G_{(2, q)}$ -/

section ProjectivePlaneGraph

/-- Points of the coordinatized projective plane $PG(2; F)$: affine points `(x, y)` in class
$P_x$, slope points at infinity $P_i$, and the vertical infinity point $P_\infty$. -/
inductive PG2Point (F : Type*) where
  /-- Affine point `(x, y)` belonging to point class $P_x$. -/
  | affine (x y : F) : PG2Point F
  /-- Slope point at infinity $P_i$. -/
  | slopeInfty (i : F) : PG2Point F
  /-- Infinity point $P_\infty$. -/
  | infty : PG2Point F

/-- Lines of the coordinatized projective plane $PG(2; F)$: non-vertical lines `[m, b]` ($y = mx+b$)
in class $L_m$, vertical lines $L_i$ ($x = i$), and the infinity line $L_\infty$. -/
inductive PG2Line (F : Type*) where
  /-- Affine line `[m, b]` given by $y = m x + b$, belonging to line class $L_m$. -/
  | affine (m b : F) : PG2Line F
  /-- Vertical line $L_i$ incident to $\{(i, j) \mid j \in F\}$ and $P_\infty$. -/
  | vertical (i : F) : PG2Line F
  /-- Infinity line $L_\infty$ incident to $\{P_i \mid i \in F\}$ and $P_\infty$. -/
  | infty : PG2Line F

/-- Canonical decomposition equivalence `PG2Point F ≃ (F × F) ⊕ F ⊕ Unit`. -/
def pg2PointEquiv (F : Type*) : PG2Point F ≃ (F × F) ⊕ F ⊕ Unit where
  toFun
    | .affine x y => .inl (x, y)
    | .slopeInfty i => .inr (.inl i)
    | .infty => .inr (.inr ())
  invFun
    | .inl (x, y) => .affine x y
    | .inr (.inl i) => .slopeInfty i
    | .inr (.inr ()) => .infty
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with ⟨x, y⟩ | i | ⟨⟩ <;> rfl

/-- Canonical decomposition equivalence `PG2Line F ≃ (F × F) ⊕ F ⊕ Unit`. -/
def pg2LineEquiv (F : Type*) : PG2Line F ≃ (F × F) ⊕ F ⊕ Unit where
  toFun
    | .affine m b => .inl (m, b)
    | .vertical i => .inr (.inl i)
    | .infty => .inr (.inr ())
  invFun
    | .inl (m, b) => .affine m b
    | .inr (.inl i) => .vertical i
    | .inr (.inr ()) => .infty
  left_inv l := by cases l <;> rfl
  right_inv s := by rcases s with ⟨m, b⟩ | i | ⟨⟩ <;> rfl

/-- Decidable equality on `PG2Point F` from `[DecidableEq F]`. -/
instance instDecidableEqPG2Point {F : Type*} [DecidableEq F] : DecidableEq (PG2Point F) :=
  (pg2PointEquiv F).injective.decidableEq

/-- Decidable equality on `PG2Line F` from `[DecidableEq F]`. -/
instance instDecidableEqPG2Line {F : Type*} [DecidableEq F] : DecidableEq (PG2Line F) :=
  (pg2LineEquiv F).injective.decidableEq

/-- Finite enumeration of `PG2Point F` from `[Fintype F]`. -/
instance instFintypePG2Point {F : Type*} [Fintype F] : Fintype (PG2Point F) :=
  Fintype.ofEquiv ((F × F) ⊕ F ⊕ Unit) (pg2PointEquiv F).symm

/-- Finite enumeration of `PG2Line F` from `[Fintype F]`. -/
instance instFintypePG2Line {F : Type*} [Fintype F] : Fintype (PG2Line F) :=
  Fintype.ofEquiv ((F × F) ⊕ F ⊕ Unit) (pg2LineEquiv F).symm

/-- Number of points in $PG(2; F)$: `q ^ 2 + q + 1`. -/
@[simp]
theorem card_pg2Point (F : Type*) [Fintype F] :
    Fintype.card (PG2Point F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Fintype.card_congr (pg2PointEquiv F)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  ring

/-- Number of lines in $PG(2; F)$: `q ^ 2 + q + 1`. -/
@[simp]
theorem card_pg2Line (F : Type*) [Fintype F] :
    Fintype.card (PG2Line F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Fintype.card_congr (pg2LineEquiv F)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  ring

/-- Point-line incidence relation on $PG(2; F)$: `[m, b]` contains `(x, y)` with `y = m * x + b`
and $P_m$; $L_i$ contains `(i, y)` and $P_\infty$; and $L_\infty$ contains $P_i$ and $P_\infty$. -/
@[expose]
def PG2Incident {F : Type*} [Semiring F] : PG2Point F → PG2Line F → Prop
  | .affine x y, .affine m b => y = m * x + b
  | .affine x _, .vertical i => x = i
  | .slopeInfty i, .affine m _ => m = i
  | .slopeInfty _, .infty => True
  | .infty, .vertical _ => True
  | .infty, .infty => True
  | _, _ => False

/-- `Membership` instance placing `p ∈ l` iff `PG2Incident p l`. -/
instance instMembershipPG2 {F : Type*} [Semiring F] : Membership (PG2Point F) (PG2Line F) where
  mem l p := PG2Incident p l

@[simp]
theorem mem_pg2Line_iff {F : Type*} [Semiring F] {p : PG2Point F} {l : PG2Line F} :
    p ∈ l ↔ PG2Incident p l := by rfl

/-- Decidable point-line incidence on $PG(2; F)$ when `[DecidableEq F]`. -/
instance instDecidablePG2Mem {F : Type*} [Semiring F] [DecidableEq F] (p : PG2Point F)
    (l : PG2Line F) : Decidable (p ∈ l) := by
  cases p <;> cases l <;> change Decidable (PG2Incident _ _) <;> dsimp only [PG2Incident] <;>
    infer_instance

/-- Canonical bijection between the points incident to `l : PG2Line F` and `F ⊕ Unit`. -/
def pointsOnPG2LineEquiv {F : Type*} [Semiring F] :
    (l : PG2Line F) → {p : PG2Point F // p ∈ l} ≃ F ⊕ Unit
  | .affine m b =>
    { toFun := fun p ↦ match p with
        | ⟨.affine x _, _⟩ => .inl x
        | ⟨.slopeInfty _, _⟩ => .inr ()
        | ⟨.infty, h⟩ => False.elim h
      invFun := fun
        | .inl x => ⟨.affine x (m * x + b), rfl⟩
        | .inr () => ⟨.slopeInfty m, rfl⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | affine x y => exact Subtype.ext (congrArg (PG2Point.affine x) hp.symm)
        | slopeInfty i => exact Subtype.ext (congrArg PG2Point.slopeInfty hp)
        | infty => exact False.elim hp
      right_inv := fun s ↦ by rcases s with x | ⟨⟩ <;> rfl }
  | .vertical i =>
    { toFun := fun p ↦ match p with
        | ⟨.affine _ y, _⟩ => .inl y
        | ⟨.infty, _⟩ => .inr ()
        | ⟨.slopeInfty _, h⟩ => False.elim h
      invFun := fun
        | .inl y => ⟨.affine i y, rfl⟩
        | .inr () => ⟨.infty, trivial⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | affine x y => exact Subtype.ext (congrArg (PG2Point.affine · y) hp.symm)
        | slopeInfty _ => exact False.elim hp
        | infty => rfl
      right_inv := fun s ↦ by rcases s with y | ⟨⟩ <;> rfl }
  | .infty =>
    { toFun := fun p ↦ match p with
        | ⟨.slopeInfty i, _⟩ => .inl i
        | ⟨.infty, _⟩ => .inr ()
        | ⟨.affine _ _, h⟩ => False.elim h
      invFun := fun
        | .inl i => ⟨.slopeInfty i, trivial⟩
        | .inr () => ⟨.infty, trivial⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | affine _ _ => exact False.elim hp
        | slopeInfty _ => rfl
        | infty => rfl
      right_inv := fun s ↦ by rcases s with i | ⟨⟩ <;> rfl }

/-- Canonical bijection between the lines incident to `p : PG2Point F` and `F ⊕ Unit`. -/
def linesThroughPG2PointEquiv {F : Type*} [Ring F] :
    (p : PG2Point F) → {l : PG2Line F // p ∈ l} ≃ F ⊕ Unit
  | .affine x y =>
    { toFun := fun l ↦ match l with
        | ⟨.affine m _, _⟩ => .inl m
        | ⟨.vertical _, _⟩ => .inr ()
        | ⟨.infty, h⟩ => False.elim h
      invFun := fun
        | .inl m => ⟨.affine m (y - m * x), by change y = m * x + (y - m * x); abel⟩
        | .inr () => ⟨.vertical x, rfl⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        cases l with
        | affine m b =>
          apply Subtype.ext; apply congrArg (PG2Line.affine m)
          change y = m * x + b at hl
          rw [hl]; abel
        | vertical i => exact Subtype.ext (congrArg PG2Line.vertical hl)
        | infty => exact False.elim hl
      right_inv := fun s ↦ by rcases s with m | ⟨⟩ <;> rfl }
  | .slopeInfty i =>
    { toFun := fun l ↦ match l with
        | ⟨.affine _ b, _⟩ => .inl b
        | ⟨.infty, _⟩ => .inr ()
        | ⟨.vertical _, h⟩ => False.elim h
      invFun := fun
        | .inl b => ⟨.affine i b, rfl⟩
        | .inr () => ⟨.infty, trivial⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        cases l with
        | affine m b => exact Subtype.ext (congrArg (PG2Line.affine · b) hl.symm)
        | vertical _ => exact False.elim hl
        | infty => rfl
      right_inv := fun s ↦ by rcases s with b | ⟨⟩ <;> rfl }
  | .infty =>
    { toFun := fun l ↦ match l with
        | ⟨.vertical i, _⟩ => .inl i
        | ⟨.infty, _⟩ => .inr ()
        | ⟨.affine _ _, h⟩ => False.elim h
      invFun := fun
        | .inl i => ⟨.vertical i, trivial⟩
        | .inr () => ⟨.infty, trivial⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        cases l with
        | affine _ _ => exact False.elim hl
        | vertical _ => rfl
        | infty => rfl
      right_inv := fun s ↦ by rcases s with i | ⟨⟩ <;> rfl }

/-- Every line in $PG(2; F)$ over a finite semiring `F` is incident to `Fintype.card F + 1`
points. -/
@[simp]
theorem pointCount_pg2Line {F : Type*} [Semiring F] [Fintype F] (l : PG2Line F) :
    Configuration.pointCount (PG2Point F) l = Fintype.card F + 1 := by
  rw [Configuration.pointCount, Nat.card_congr (pointsOnPG2LineEquiv l)]
  simp [Nat.card_eq_fintype_card]

/-- Every point in $PG(2; F)$ over a finite ring `F` is incident to `Fintype.card F + 1` lines. -/
@[simp]
theorem lineCount_pg2Point {F : Type*} [Ring F] [Fintype F] (p : PG2Point F) :
    Configuration.lineCount (PG2Line F) p = Fintype.card F + 1 := by
  rw [Configuration.lineCount, Nat.card_congr (linesThroughPG2PointEquiv p)]
  simp [Nat.card_eq_fintype_card]

private def vec3 {F : Type*} (a b c : F) : Fin 3 → F
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] private lemma vec3_zero {F : Type*} (a b c : F) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_one {F : Type*} (a b c : F) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_two {F : Type*} (a b c : F) : vec3 a b c 2 = c := rfl

private lemma vec3_ne_zero_of_fst {F : Type*} [Zero F] {a b c : F} (ha : a ≠ 0) :
    vec3 a b c ≠ 0 := fun h ↦ ha (congrFun h 0)

private lemma vec3_ne_zero_of_snd {F : Type*} [Zero F] {a b c : F} (hb : b ≠ 0) :
    vec3 a b c ≠ 0 := fun h ↦ hb (congrFun h 1)

private lemma vec3_ne_zero_of_trd {F : Type*} [Zero F] {a b c : F} (hc : c ≠ 0) :
    vec3 a b c ≠ 0 := fun h ↦ hc (congrFun h 2)

private def pg2PointToProj {F : Type*} [Field F] : PG2Point F → ℙ F (Fin 3 → F)
  | .affine x y => Projectivization.mk F (vec3 x y 1) (vec3_ne_zero_of_trd one_ne_zero)
  | .slopeInfty i => Projectivization.mk F (vec3 1 i 0) (vec3_ne_zero_of_fst one_ne_zero)
  | .infty => Projectivization.mk F (vec3 0 1 0) (vec3_ne_zero_of_snd one_ne_zero)

private def pg2LineToProj {F : Type*} [Field F] : PG2Line F → ℙ F (Fin 3 → F)
  | .affine m b =>
    Projectivization.mk F (vec3 m (-1) b) (vec3_ne_zero_of_snd (neg_ne_zero.mpr one_ne_zero))
  | .vertical i => Projectivization.mk F (vec3 1 0 (-i)) (vec3_ne_zero_of_fst one_ne_zero)
  | .infty => Projectivization.mk F (vec3 0 0 1) (vec3_ne_zero_of_trd one_ne_zero)

private lemma unpack_proj_mk_eq {F : Type*} [Field F] {v w : Fin 3 → F} {hv : v ≠ 0} {hw : w ≠ 0}
    (h : Projectivization.mk F v hv = Projectivization.mk F w hw) :
    ∃ a : F, v 0 = a * w 0 ∧ v 1 = a * w 1 ∧ v 2 = a * w 2 := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F v w hv hw).mp h
  exact ⟨a, (congrFun ha 0).symm, (congrFun ha 1).symm, (congrFun ha 2).symm⟩

private lemma bijective_pg2PointToProj (F : Type*) [Field F] :
    Bijective (pg2PointToProj (F := F)) := by
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ h
    cases p₁ <;> cases p₂ <;>
      (unfold pg2PointToProj at h
       dsimp only at h
       obtain ⟨a, h0, h1, h2⟩ := unpack_proj_mk_eq h
       clear h
       simp only [vec3_zero, vec3_one, vec3_two, mul_zero, mul_one] at h0 h1 h2)
    · rw [← h2, one_mul] at h0 h1; rw [h0, h1]
    · exact absurd h2 one_ne_zero
    · exact absurd h2 one_ne_zero
    · rw [← h2, zero_mul] at h0; exact absurd h0 one_ne_zero
    · rw [← h0, one_mul] at h1; rw [h1]
    · exact absurd h0 one_ne_zero
    · rw [← h2, zero_mul] at h1; exact absurd h1 one_ne_zero
    · rw [← h0, zero_mul] at h1; exact absurd h1 one_ne_zero
    · rfl
  · intro v
    induction v using Projectivization.ind with
    | h w hw =>
      by_cases hw2 : w 2 ≠ 0
      · refine ⟨.affine (w 0 / w 2) (w 1 / w 2), ?_⟩
        unfold pg2PointToProj; dsimp only
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨(w 2)⁻¹, ?_⟩
        ext j; fin_cases j <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hw2]
      · push Not at hw2
        by_cases hw0 : w 0 ≠ 0
        · refine ⟨.slopeInfty (w 1 / w 0), ?_⟩
          unfold pg2PointToProj; dsimp only
          rw [Projectivization.mk_eq_mk_iff']
          refine ⟨(w 0)⁻¹, ?_⟩
          ext j; fin_cases j <;> simp [hw2, div_eq_inv_mul, inv_mul_cancel₀ hw0]
        · push Not at hw0
          have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw (by ext j; fin_cases j <;> assumption)
          refine ⟨.infty, ?_⟩
          unfold pg2PointToProj; dsimp only
          rw [Projectivization.mk_eq_mk_iff']
          refine ⟨(w 1)⁻¹, ?_⟩
          ext j; fin_cases j <;> simp [hw0, hw2, inv_mul_cancel₀ hw1]

private lemma bijective_pg2LineToProj (F : Type*) [Field F] :
    Bijective (pg2LineToProj (F := F)) := by
  refine ⟨?_, ?_⟩
  · intro l₁ l₂ h
    cases l₁ <;> cases l₂ <;>
      (unfold pg2LineToProj at h
       dsimp only at h
       obtain ⟨a, h0, h1, h2⟩ := unpack_proj_mk_eq h
       clear h
       simp only [vec3_zero, vec3_one, vec3_two, mul_zero, mul_one, mul_neg] at h0 h1 h2)
    · have ha : 1 = a := neg_inj.mp h1
      rw [← ha, one_mul] at h0 h2; rw [h0, h2]
    · exact absurd (neg_eq_zero.mp h1) one_ne_zero
    · exact absurd (neg_eq_zero.mp h1) one_ne_zero
    · have ha : a = 0 := neg_eq_zero.mp h1.symm
      rw [ha, zero_mul] at h0; exact absurd h0 one_ne_zero
    · rw [← h0, one_mul] at h2; rw [neg_inj.mp h2]
    · exact absurd h0 one_ne_zero
    · have ha : a = 0 := neg_eq_zero.mp h1.symm
      rw [ha, zero_mul] at h2; exact absurd h2 one_ne_zero
    · rw [← h0, zero_mul, neg_zero] at h2; exact absurd h2 one_ne_zero
    · rfl
  · intro v
    induction v using Projectivization.ind with
    | h w hw =>
      by_cases hw1 : w 1 ≠ 0
      · refine ⟨.affine (-(w 0 / w 1)) (-(w 2 / w 1)), ?_⟩
        unfold pg2LineToProj; dsimp only
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨-(w 1)⁻¹, ?_⟩
        ext j; fin_cases j <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hw1]
      · push Not at hw1
        by_cases hw0 : w 0 ≠ 0
        · refine ⟨.vertical (-(w 2 / w 0)), ?_⟩
          unfold pg2LineToProj; dsimp only
          rw [Projectivization.mk_eq_mk_iff']
          refine ⟨(w 0)⁻¹, ?_⟩
          ext j; fin_cases j <;> simp [hw1, div_eq_inv_mul, inv_mul_cancel₀ hw0]
        · push Not at hw0
          have hw2 : w 2 ≠ 0 := fun hw2 ↦ hw (by ext j; fin_cases j <;> assumption)
          refine ⟨.infty, ?_⟩
          unfold pg2LineToProj; dsimp only
          rw [Projectivization.mk_eq_mk_iff']
          refine ⟨(w 2)⁻¹, ?_⟩
          ext j; fin_cases j <;> simp [hw0, hw1, inv_mul_cancel₀ hw2]

private lemma eq_of_dot_affine {F : Type*} [CommRing F] {x y m b : F}
    (h : x * m + y * -1 + 1 * b = 0) : y = m * x + b := by
  have hy : y - (m * x + b) = -(x * m + y * -1 + 1 * b) := by ring
  exact sub_eq_zero.mp (by rw [hy, h, neg_zero])

private lemma eq_of_dot_vertical {F : Type*} [CommRing F] {x y i : F}
    (h : x * 1 + y * 0 + 1 * -i = 0) : x = i := by
  have hx : x - i = x * 1 + y * 0 + 1 * -i := by ring
  exact sub_eq_zero.mp (hx.trans h)

private lemma eq_of_dot_slope {F : Type*} [CommRing F] {i m b : F}
    (h : 1 * m + i * -1 + 0 * b = 0) : m = i := by
  have hm : m - i = 1 * m + i * -1 + 0 * b := by ring
  exact sub_eq_zero.mp (hm.trans h)

/-- Explicit incidence isomorphism between the coordinatized projective plane
`(PG2Point F, PG2Line F)` and `Configuration.ofField` on `ℙ F (Fin 3 → F)`. -/
noncomputable def pg2IsoProjectivization (F : Type*) [Field F] :
    Configuration.Iso (PG2Point F) (PG2Line F) (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F)) where
  pointEquiv := Equiv.ofBijective pg2PointToProj (bijective_pg2PointToProj F)
  lineEquiv := Equiv.ofBijective pg2LineToProj (bijective_pg2LineToProj F)
  mem_iff' {p l} := by
    rw [Configuration.ofField.mem_iff, mem_pg2Line_iff]
    cases p <;> cases l <;>
      (simp only [Equiv.ofBijective_apply]
       unfold pg2PointToProj pg2LineToProj PG2Incident
       dsimp only
       simp only [Projectivization.orthogonal_mk, dotProduct, Fin.sum_univ_three,
         vec3_zero, vec3_one, vec3_two])
    · exact ⟨eq_of_dot_affine, fun h ↦ by rw [h]; ring⟩
    · exact ⟨eq_of_dot_vertical, fun h ↦ by rw [h]; ring⟩
    · simp
    · exact ⟨eq_of_dot_slope, fun h ↦ by rw [h]; ring⟩
    · simp
    · simp
    · simp
    · simp
    · simp

/-- `Configuration.ProjectivePlane` structure on `(PG2Point F, PG2Line F)` over any field `F`. -/
noncomputable instance instProjectivePlanePG2 (F : Type*) [Field F] :
    Configuration.ProjectivePlane (PG2Point F) (PG2Line F) := by
  classical
  exact (pg2IsoProjectivization F).symm.projectivePlane

/-- The projective plane $PG(2; F)$ over a finite field `F` has order `Fintype.card F`. -/
@[simp]
theorem order_pg2 (F : Type*) [Field F] [Fintype F] :
    Configuration.ProjectivePlane.order (PG2Point F) (PG2Line F) = Fintype.card F := by
  have h := Configuration.ProjectivePlane.lineCount_eq (PG2Line F) (PG2Point.infty : PG2Point F)
  rw [lineCount_pg2Point] at h
  omega

/-- The incidence graph $G_{(2, q)}$ of the projective plane $PG(2; F)$, realized as the Levi
incidence graph `Configuration.leviGraph (PG2Point F) (PG2Line F)`. -/
@[expose]
def projectivePlaneGraph (F : Type*) [Semiring F] : SimpleGraph (PG2Point F ⊕ PG2Line F) :=
  Configuration.leviGraph (PG2Point F) (PG2Line F)

/-- Decidable adjacency on `projectivePlaneGraph F` when `[DecidableEq F]`. -/
instance instDecidableRelProjectivePlaneGraphAdj {F : Type*} [Semiring F] [DecidableEq F] :
    DecidableRel (projectivePlaneGraph F).Adj :=
  Configuration.instDecidableRelLeviGraphAdj (PG2Point F) (PG2Line F)

/-- Order of $G_{(2, q)}$: `2 * q ^ 2 + 2 * q + 2` vertices. -/
theorem card_projectivePlaneGraph_verts (F : Type*) [Fintype F] :
    Fintype.card (PG2Point F ⊕ PG2Line F) =
      2 * Fintype.card F ^ 2 + 2 * Fintype.card F + 2 := by
  rw [Fintype.card_sum, card_pg2Point, card_pg2Line]
  ring

/-- $G_{(2, q)}$ is `(q + 1)`-regular over any finite field `F`. -/
theorem isRegularOfDegree_projectivePlaneGraph (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    (projectivePlaneGraph F).IsRegularOfDegree (Fintype.card F + 1) := by
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  unfold projectivePlaneGraph
  rcases u with p | l
  · rw [Configuration.natCard_neighborSet_leviGraph_inl]
    exact lineCount_pg2Point p
  · rw [Configuration.natCard_neighborSet_leviGraph_inr]
    exact pointCount_pg2Line l

/-- $G_{(2, q)}$ has diameter `3` over any field `F`. -/
@[simp]
theorem diam_projectivePlaneGraph (F : Type*) [Field F] :
    (projectivePlaneGraph F).diam = 3 := by
  rw [projectivePlaneGraph]
  exact Configuration.ProjectivePlane.diam_leviGraph

/-- $G_{(2, q)}$ has extended girth `6` over any field `F`. -/
@[simp]
theorem egirth_projectivePlaneGraph (F : Type*) [Field F] :
    (projectivePlaneGraph F).egirth = 6 := by
  rw [projectivePlaneGraph]
  exact Configuration.ProjectivePlane.egirth_leviGraph

/-- $G_{(2, q)}$ has girth `6` over any field `F`. -/
@[simp]
theorem girth_projectivePlaneGraph (F : Type*) [Field F] :
    (projectivePlaneGraph F).girth = 6 := by
  rw [projectivePlaneGraph]
  exact Configuration.ProjectivePlane.girth_leviGraph

/-- $G_{(2, q)}$ attains the girth-six Moore bound and forms a `[0, q + 1; 6]`-mixed cage. -/
theorem isMixedCage_projectivePlaneGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (MixedGraph.ofSimpleGraph (projectivePlaneGraph F)).IsMixedCage 0 (Fintype.card F + 1) 6 := by
  rw [MixedGraph.isMixedCage_iff]
  refine ⟨⟨Sum.inl .infty⟩, ?_, ?_⟩
  · rw [MixedGraph.isMixedRegularOfGirth_ofSimpleGraph_iff]
    exact ⟨isRegularOfDegree_projectivePlaneGraph F, girth_projectivePlaneGraph F⟩
  · intro n hn_ex
    obtain ⟨hn, Y, _, _, hY⟩ := MixedGraph.existsMixedRegularGirthOfOrder_iff.mp hn_ex
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hY_digon : Y.digon.IsRegularOfDegree (Fintype.card F + 1) :=
      hY.isMixedRegular.digon_isRegularOfDegree
    have heg_Y : 6 ≤ Y.digon.egirth := by
      have hm : Y.mixedEgirth = 6 :=
        (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq (by decide : (6 : ℕ) ≠ 0)).mp hY.mixedGirth_eq
      exact hm ▸ Y.mixedEgirth_le_digon_egirth
    have hmoore := SimpleGraph.moore_bound_of_six_le_egirth hY_digon (Nat.succ_pos _) heg_Y
    rw [Fintype.card_fin] at hmoore
    rw [card_projectivePlaneGraph_verts]
    set q := Fintype.card F
    have hsq : (q + 1) ^ 2 - (q + 1) + 1 = q ^ 2 + q + 1 := by
      have : (q + 1) ^ 2 = (q ^ 2 + q) + (q + 1) := by ring
      omega
    rw [hsq] at hmoore
    linarith

/-- $G_{(2, q)}$ is `(q + 1)`-regular rather than `q`-regular, so it is not a
`[0, q; 6]`-mixed cage (`arxiv.tex:111` writes `[0, q; 6]` for `[0, q + 1; 6]`). -/
theorem not_isMixedCage_projectivePlaneGraph_zero_card (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    ¬ (MixedGraph.ofSimpleGraph (projectivePlaneGraph F)).IsMixedCage 0 (Fintype.card F) 6 := by
  intro h
  obtain ⟨-, hreg, -⟩ := MixedGraph.isMixedCage_iff.mp h
  rw [MixedGraph.isMixedRegularOfGirth_ofSimpleGraph_iff] at hreg
  have h1 := hreg.1 (Sum.inl .infty)
  have h2 := isRegularOfDegree_projectivePlaneGraph F (Sum.inl .infty)
  omega

end ProjectivePlaneGraph

/-! ### 2. Elliptic Semiplane Graph $G_q$ of Type $L$ -/

section EllipticSemiplaneGraph

/-- Vertex part $\mathcal{L}_b = \{[m, b] \mid m \in F \setminus \{0\}\}$ inside
`PG2Point F ⊕ PG2Line F`. -/
def lineSet {F : Type*} [Zero F] (b : F) : Set (PG2Point F ⊕ PG2Line F) :=
  {v | ∃ m : F, m ≠ 0 ∧ v = Sum.inr (.affine m b)}

/-- Vertex part $\mathcal{P}_y = \{(x, y) \mid x \in F \setminus \{0\}\}$ inside
`PG2Point F ⊕ PG2Line F`. -/
def pointSet {F : Type*} [Zero F] (y : F) : Set (PG2Point F ⊕ PG2Line F) :=
  {v | ∃ x : F, x ≠ 0 ∧ v = Sum.inl (.affine x y)}

/-- Vertex part $\mathcal{L}_\infty = \{L_i \mid i \in F \setminus \{0\}\}$ inside
`PG2Point F ⊕ PG2Line F`. -/
def inftyLineSet (F : Type*) [Zero F] : Set (PG2Point F ⊕ PG2Line F) :=
  {v | ∃ i : F, i ≠ 0 ∧ v = Sum.inr (.vertical i)}

/-- Vertex part $\mathcal{P}_\infty = \{P_i \mid i \in F \setminus \{0\}\}$ inside
`PG2Point F ⊕ PG2Line F`. -/
def inftyPointSet (F : Type*) [Zero F] : Set (PG2Point F ⊕ PG2Line F) :=
  {v | ∃ i : F, i ≠ 0 ∧ v = Sum.inl (.slopeInfty i)}

/-- Vertex set of the type-$L$ elliptic semiplane incidence graph $G_q$:
$(\bigcup_{b \in F} \mathcal{L}_b) \cup (\bigcup_{y \in F} \mathcal{P}_y) \cup
\mathcal{L}_\infty \cup \mathcal{P}_\infty$. -/
def ellipticSemiplaneVerts (F : Type*) [Zero F] : Set (PG2Point F ⊕ PG2Line F) :=
  (⋃ b : F, lineSet b) ∪ (⋃ y : F, pointSet y) ∪ inftyLineSet F ∪ inftyPointSet F

/-- Characterization of membership in `ellipticSemiplaneVerts F` by vertex constructor. -/
@[simp]
theorem mem_ellipticSemiplaneVerts_iff {F : Type*} [Zero F] {v : PG2Point F ⊕ PG2Line F} :
    v ∈ ellipticSemiplaneVerts F ↔
      match v with
      | Sum.inl (.affine x _) => x ≠ 0
      | Sum.inl (.slopeInfty i) => i ≠ 0
      | Sum.inl .infty => False
      | Sum.inr (.affine m _) => m ≠ 0
      | Sum.inr (.vertical i) => i ≠ 0
      | Sum.inr .infty => False := by
  unfold ellipticSemiplaneVerts lineSet pointSet inftyLineSet inftyPointSet
  rcases v with (⟨x, y⟩ | i | _) | (⟨m, b⟩ | i | _) <;> simp

/-- Selecting `ellipticSemiplaneVerts F` is equivalent to deleting $L_0$ together with all points
incident to $L_0$, and deleting $P_0$ together with all lines incident to $P_0$. -/
theorem ellipticSemiplaneVerts_eq_compl_deleted (F : Type*) [Semiring F] :
    ellipticSemiplaneVerts F =
      ({Sum.inr (.vertical (0 : F))} ∪ {v | ∃ p : PG2Point F, p ∈ PG2Line.vertical (0 : F) ∧
          v = Sum.inl p} ∪
        {Sum.inl (.slopeInfty (0 : F))} ∪ {v | ∃ l : PG2Line F, PG2Point.slopeInfty (0 : F) ∈ l ∧
          v = Sum.inr l})ᶜ := by
  ext v
  rcases v with (⟨x, y⟩ | i | _) | (⟨m, b⟩ | i | _) <;>
    (simp only [mem_ellipticSemiplaneVerts_iff, mem_pg2Line_iff]
     unfold PG2Incident
     simp [eq_comm])

/-- Incidence graph $G_q$ of the elliptic semiplane of type $L$, defined as the induced subgraph of
$G_{(2, q)}$ on `ellipticSemiplaneVerts F`. -/
@[expose]
def ellipticSemiplaneGraph (F : Type*) [Semiring F] : SimpleGraph (ellipticSemiplaneVerts F) :=
  (projectivePlaneGraph F).induce (ellipticSemiplaneVerts F)

/-- The infinity slope point $P_0$ does not lie on the vertical line $L_0$. -/
theorem slopeInfty_zero_notMem_vertical_zero {F : Type*} [Semiring F] :
    (PG2Point.slopeInfty (0 : F)) ∉ PG2Line.vertical (0 : F) := by
  rw [mem_pg2Line_iff]
  exact False.elim

/-- Characterization of `v ∈ ellipticSemiplaneVerts F` in terms of avoiding the deleted
non-incident pair `(.vertical 0, .slopeInfty 0)`. -/
theorem mem_ellipticSemiplaneVerts_iff_not_deleted {F : Type*} [Semiring F]
    {v : PG2Point F ⊕ PG2Line F} :
    v ∈ ellipticSemiplaneVerts F ↔
      match v with
      | .inl p => p ∉ PG2Line.vertical (0 : F) ∧ p ≠ PG2Point.slopeInfty (0 : F)
      | .inr l => PG2Point.slopeInfty (0 : F) ∉ l ∧ l ≠ PG2Line.vertical (0 : F) := by
  rcases v with (⟨x, y⟩ | i | _) | (⟨m, b⟩ | i | _) <;>
    simp [mem_ellipticSemiplaneVerts_iff, PG2Incident]

/-- Canonical graph isomorphism identifying the paper's induced elliptic semiplane graph
`ellipticSemiplaneGraph F` with `Configuration.ellipticSemiplaneGraph` on `(PG2Point F, PG2Line F)`
with deleted non-incident pair `(L_0, P_0)`. -/
def ellipticSemiplaneGraphIsoCanonical (F : Type*) [Semiring F] :
    ellipticSemiplaneGraph F ≃g
      Configuration.ellipticSemiplaneGraph (PG2Point F) (PG2Line F)
        (.vertical 0) (.slopeInfty 0) where
  toEquiv :=
    { toFun := fun
        | ⟨Sum.inl p, hp⟩ => Sum.inl ⟨p, mem_ellipticSemiplaneVerts_iff_not_deleted.mp hp⟩
        | ⟨Sum.inr l, hl⟩ => Sum.inr ⟨l, mem_ellipticSemiplaneVerts_iff_not_deleted.mp hl⟩
      invFun := fun
        | Sum.inl p => ⟨Sum.inl p.1, mem_ellipticSemiplaneVerts_iff_not_deleted.mpr p.2⟩
        | Sum.inr l => ⟨Sum.inr l.1, mem_ellipticSemiplaneVerts_iff_not_deleted.mpr l.2⟩
      left_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl }
  map_rel_iff' {u v} := by
    rcases u with ⟨u | u, hu⟩ <;> rcases v with ⟨v | v, hv⟩ <;> rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_apply_inl {F : Type*} [Semiring F]
    {p : PG2Point F} (hp : Sum.inl p ∈ ellipticSemiplaneVerts F) :
    ellipticSemiplaneGraphIsoCanonical F ⟨Sum.inl p, hp⟩ =
      Sum.inl ⟨p, mem_ellipticSemiplaneVerts_iff_not_deleted.mp hp⟩ := by
  unfold ellipticSemiplaneGraphIsoCanonical
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_apply_inr {F : Type*} [Semiring F]
    {l : PG2Line F} (hl : Sum.inr l ∈ ellipticSemiplaneVerts F) :
    ellipticSemiplaneGraphIsoCanonical F ⟨Sum.inr l, hl⟩ =
      Sum.inr ⟨l, mem_ellipticSemiplaneVerts_iff_not_deleted.mp hl⟩ := by
  unfold ellipticSemiplaneGraphIsoCanonical
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_symm_apply_inl {F : Type*} [Semiring F]
    (p : Configuration.EllipticSemiplanePoint (PG2Point F)
      (PG2Line.vertical (0 : F)) (PG2Point.slopeInfty (0 : F))) :
    (ellipticSemiplaneGraphIsoCanonical F).symm (Sum.inl p) =
      ⟨Sum.inl p.1, mem_ellipticSemiplaneVerts_iff_not_deleted.mpr p.2⟩ := by
  unfold ellipticSemiplaneGraphIsoCanonical
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_symm_apply_inr {F : Type*} [Semiring F]
    (l : Configuration.EllipticSemiplaneLine (PG2Line F)
      (PG2Line.vertical (0 : F)) (PG2Point.slopeInfty (0 : F))) :
    (ellipticSemiplaneGraphIsoCanonical F).symm (Sum.inr l) =
      ⟨Sum.inr l.1, mem_ellipticSemiplaneVerts_iff_not_deleted.mpr l.2⟩ := by
  unfold ellipticSemiplaneGraphIsoCanonical
  rfl

/-- Explicit coordinate representation of the vertices of $G_q$: points `(x, y)` ($x \in F^\times$),
infinity points $P_i$ ($i \in F^\times$), lines `[m, b]` ($m \in F^\times$), and vertical lines
$L_i$ ($i \in F^\times$). -/
inductive SemiplaneCoord (F : Type*) [Monoid F] where
  /-- Affine point `(x, y)` in part $\mathcal{P}_y$ with $x \in F^\times$. -/
  | point (x : Fˣ) (y : F) : SemiplaneCoord F
  /-- Slope infinity point $P_i$ in part $\mathcal{P}_\infty$ with $i \in F^\times$. -/
  | inftyPoint (i : Fˣ) : SemiplaneCoord F
  /-- Affine line `[m, b]` in part $\mathcal{L}_b$ with $m \in F^\times$. -/
  | line (m : Fˣ) (b : F) : SemiplaneCoord F
  /-- Vertical line $L_i$ in part $\mathcal{L}_\infty$ with $i \in F^\times$. -/
  | inftyLine (i : Fˣ) : SemiplaneCoord F

/-- Canonical decomposition equivalence `SemiplaneCoord F ≃ ((Fˣ × F) ⊕ Fˣ) ⊕ ((Fˣ × F) ⊕ Fˣ)`. -/
def semiplaneCoordSumEquiv (F : Type*) [Monoid F] :
    SemiplaneCoord F ≃ ((Fˣ × F) ⊕ Fˣ) ⊕ ((Fˣ × F) ⊕ Fˣ) where
  toFun
    | .point x y => .inl (.inl (x, y))
    | .inftyPoint i => .inl (.inr i)
    | .line m b => .inr (.inl (m, b))
    | .inftyLine i => .inr (.inr i)
  invFun
    | .inl (.inl (x, y)) => .point x y
    | .inl (.inr i) => .inftyPoint i
    | .inr (.inl (m, b)) => .line m b
    | .inr (.inr i) => .inftyLine i
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with (⟨x, y⟩ | i) | (⟨m, b⟩ | i) <;> rfl

/-- Decidable equality on `SemiplaneCoord F` when `[DecidableEq F]`. -/
instance instDecidableEqSemiplaneCoord {F : Type*} [Monoid F] [DecidableEq F] :
    DecidableEq (SemiplaneCoord F) :=
  (semiplaneCoordSumEquiv F).injective.decidableEq

/-- Canonical bijection between `SemiplaneCoord F` and `ellipticSemiplaneVerts F` over any
`[GroupWithZero F]`. -/
def semiplaneCoordEquiv (F : Type*) [GroupWithZero F] :
    SemiplaneCoord F ≃ ellipticSemiplaneVerts F where
  toFun
    | .point x y => ⟨Sum.inl (.affine x.val y), by simp [Units.ne_zero]⟩
    | .inftyPoint i => ⟨Sum.inl (.slopeInfty i.val), by simp [Units.ne_zero]⟩
    | .line m b => ⟨Sum.inr (.affine m.val b), by simp [Units.ne_zero]⟩
    | .inftyLine i => ⟨Sum.inr (.vertical i.val), by simp [Units.ne_zero]⟩
  invFun v :=
    match v with
    | ⟨Sum.inl (.affine x y), hv⟩ => .point (Units.mk0 x (by simpa using hv)) y
    | ⟨Sum.inl (.slopeInfty i), hv⟩ => .inftyPoint (Units.mk0 i (by simpa using hv))
    | ⟨Sum.inl .infty, hv⟩ => False.elim (by simp at hv)
    | ⟨Sum.inr (.affine m b), hv⟩ => .line (Units.mk0 m (by simpa using hv)) b
    | ⟨Sum.inr (.vertical i), hv⟩ => .inftyLine (Units.mk0 i (by simpa using hv))
    | ⟨Sum.inr .infty, hv⟩ => False.elim (by simp at hv)
  left_inv c := by cases c <;> simp
  right_inv := fun ⟨v, hv⟩ ↦ by
    rcases v with (⟨x, y⟩ | i | _) | (⟨m, b⟩ | i | _)
    · rfl
    · rfl
    · exact False.elim (by simp at hv)
    · rfl
    · rfl
    · exact False.elim (by simp at hv)

@[simp]
theorem coe_semiplaneCoordEquiv_point {F : Type*} [GroupWithZero F] (x : Fˣ) (y : F) :
    (semiplaneCoordEquiv F (.point x y) : PG2Point F ⊕ PG2Line F) = Sum.inl (.affine x.val y) := by
  rfl

@[simp]
theorem coe_semiplaneCoordEquiv_inftyPoint {F : Type*} [GroupWithZero F] (i : Fˣ) :
    (semiplaneCoordEquiv F (.inftyPoint i) : PG2Point F ⊕ PG2Line F) =
      Sum.inl (.slopeInfty i.val) := by
  rfl

@[simp]
theorem coe_semiplaneCoordEquiv_line {F : Type*} [GroupWithZero F] (m : Fˣ) (b : F) :
    (semiplaneCoordEquiv F (.line m b) : PG2Point F ⊕ PG2Line F) = Sum.inr (.affine m.val b) := by
  rfl

@[simp]
theorem coe_semiplaneCoordEquiv_inftyLine {F : Type*} [GroupWithZero F] (i : Fˣ) :
    (semiplaneCoordEquiv F (.inftyLine i) : PG2Point F ⊕ PG2Line F) =
      Sum.inr (.vertical i.val) := by
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_coord_point {F : Type*} [Field F]
    (x : Fˣ) (y : F) :
    ellipticSemiplaneGraphIsoCanonical F (semiplaneCoordEquiv F (.point x y)) =
      Sum.inl ⟨.affine x.val y, by simp [PG2Incident, Units.ne_zero]⟩ := by
  unfold semiplaneCoordEquiv ellipticSemiplaneGraphIsoCanonical
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_coord_inftyPoint {F : Type*} [Field F] (i : Fˣ) :
    ellipticSemiplaneGraphIsoCanonical F (semiplaneCoordEquiv F (.inftyPoint i)) =
      Sum.inl ⟨.slopeInfty i.val, by simp [PG2Incident, Units.ne_zero]⟩ := by
  unfold semiplaneCoordEquiv ellipticSemiplaneGraphIsoCanonical
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_coord_line {F : Type*} [Field F]
    (m : Fˣ) (b : F) :
    ellipticSemiplaneGraphIsoCanonical F (semiplaneCoordEquiv F (.line m b)) =
      Sum.inr ⟨.affine m.val b, by simp [PG2Incident, Units.ne_zero]⟩ := by
  unfold semiplaneCoordEquiv ellipticSemiplaneGraphIsoCanonical
  rfl

@[simp]
theorem ellipticSemiplaneGraphIsoCanonical_coord_inftyLine {F : Type*} [Field F] (i : Fˣ) :
    ellipticSemiplaneGraphIsoCanonical F (semiplaneCoordEquiv F (.inftyLine i)) =
      Sum.inr ⟨.vertical i.val, by simp [PG2Incident, Units.ne_zero]⟩ := by
  unfold semiplaneCoordEquiv ellipticSemiplaneGraphIsoCanonical
  rfl

/-- Decidable membership in `ellipticSemiplaneVerts F` when `[Zero F] [DecidableEq F]`. -/
instance instDecidableMemEllipticSemiplaneVerts {F : Type*} [Zero F] [DecidableEq F]
    (v : PG2Point F ⊕ PG2Line F) : Decidable (v ∈ ellipticSemiplaneVerts F) := by
  rcases v with (⟨x, y⟩ | i | _) | (⟨m, b⟩ | i | _) <;>
    exact decidable_of_iff _ mem_ellipticSemiplaneVerts_iff.symm

/-- Finite enumeration of `SemiplaneCoord F` when `[GroupWithZero F] [Fintype F] [DecidableEq F]`.
-/
instance instFintypeSemiplaneCoord {F : Type*} [GroupWithZero F] [Fintype F] [DecidableEq F] :
    Fintype (SemiplaneCoord F) :=
  Fintype.ofEquiv (((Fˣ × F) ⊕ Fˣ) ⊕ ((Fˣ × F) ⊕ Fˣ)) (semiplaneCoordSumEquiv F).symm

/-- Finite enumeration of `ellipticSemiplaneVerts F` when `[Field F] [Fintype F] [DecidableEq F]`.
-/
instance instFintypeEllipticSemiplaneVerts {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype (ellipticSemiplaneVerts F) :=
  Subtype.fintype (fun v ↦ v ∈ ellipticSemiplaneVerts F)

/-- Decidable adjacency on `ellipticSemiplaneGraph F` when `[DecidableEq F]`. -/
instance instDecidableRelEllipticSemiplaneGraphAdj {F : Type*} [Semiring F] [DecidableEq F] :
    DecidableRel (ellipticSemiplaneGraph F).Adj :=
  fun u v ↦ instDecidableRelProjectivePlaneGraphAdj u.1 v.1

/-- Nonemptiness of `ellipticSemiplaneVerts F` over any nontrivial `[MulZeroOneClass F]`. -/
instance instNonemptyEllipticSemiplaneVerts {F : Type*} [MulZeroOneClass F] [Nontrivial F] :
    Nonempty (ellipticSemiplaneVerts F) :=
  ⟨⟨Sum.inr (.vertical 1), by simp [mem_ellipticSemiplaneVerts_iff]⟩⟩

/-- Adjacency characterization of `ellipticSemiplaneGraph F` in `SemiplaneCoord F` coordinates. -/
theorem ellipticSemiplaneGraph_adj_coord {F : Type*} [Field F] (u v : SemiplaneCoord F) :
    (ellipticSemiplaneGraph F).Adj (semiplaneCoordEquiv F u) (semiplaneCoordEquiv F v) ↔
      match u, v with
      | .point x y, .line m b => y = m.val * x.val + b
      | .line m b, .point x y => y = m.val * x.val + b
      | .point x _, .inftyLine i => x = i
      | .inftyLine i, .point x _ => x = i
      | .inftyPoint i, .line m _ => m = i
      | .line m _, .inftyPoint i => m = i
      | _, _ => False := by
  change (Configuration.leviGraph (PG2Point F) (PG2Line F)).Adj
    (semiplaneCoordEquiv F u : PG2Point F ⊕ PG2Line F)
    (semiplaneCoordEquiv F v : PG2Point F ⊕ PG2Line F) ↔ _
  cases u <;> cases v <;>
    simp [PG2Incident, Units.ext_iff, eq_comm]

/-- Number of vertices of $G_q$: `2 * (q - 1) * (q + 1)`. -/
theorem card_ellipticSemiplaneVerts (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (ellipticSemiplaneVerts F) =
      2 * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  rw [Fintype.card_congr (ellipticSemiplaneGraphIsoCanonical F).toEquiv,
    Configuration.fintypeCard_ellipticSemiplaneGraph_verts
      (slopeInfty_zero_notMem_vertical_zero (F := F)),
    order_pg2 F]

/-- Expanded vertex-count formula for $G_q$: `2 * q ^ 2 - 2`. -/
theorem card_ellipticSemiplaneVerts_eq_two_mul_sq_sub_two (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    Fintype.card (ellipticSemiplaneVerts F) = 2 * Fintype.card F ^ 2 - 2 := by
  rw [Fintype.card_congr (ellipticSemiplaneGraphIsoCanonical F).toEquiv,
    Configuration.fintypeCard_ellipticSemiplaneGraph_verts_eq_two_mul_sq_sub_two
      (slopeInfty_zero_notMem_vertical_zero (F := F)),
    order_pg2 F]

/-- Every vertex of $G_q$ has undirected degree `Fintype.card F` (`q`). -/
theorem isRegularOfDegree_ellipticSemiplaneGraph (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    (ellipticSemiplaneGraph F).IsRegularOfDegree (Fintype.card F) := by
  intro v
  let φ := ellipticSemiplaneGraphIsoCanonical F
  have hreg := Configuration.isRegularOfDegree_ellipticSemiplaneGraph
    (PG2Point F) (PG2Line F) (.vertical 0) (.slopeInfty 0) (φ v)
  rw [order_pg2 F] at hreg
  exact (φ.degree_eq v).symm.trans hreg

/-- Extended girth of $G_q$: `(ellipticSemiplaneGraph F).egirth = 6` over any field `F`. -/
@[simp]
theorem egirth_ellipticSemiplaneGraph (F : Type*) [Field F] :
    (ellipticSemiplaneGraph F).egirth = 6 := by
  rw [(ellipticSemiplaneGraphIsoCanonical F).egirth_eq,
    Configuration.egirth_ellipticSemiplaneGraph
      (slopeInfty_zero_notMem_vertical_zero (F := F))]

/-- Girth of $G_q$: `(ellipticSemiplaneGraph F).girth = 6` over any field `F`. -/
@[simp]
theorem girth_ellipticSemiplaneGraph (F : Type*) [Field F] :
    (ellipticSemiplaneGraph F).girth = 6 := by
  rw [(ellipticSemiplaneGraphIsoCanonical F).girth_eq,
    Configuration.girth_ellipticSemiplaneGraph
      (slopeInfty_zero_notMem_vertical_zero (F := F))]

end EllipticSemiplaneGraph

end Papers.arxiv_2503_17152
