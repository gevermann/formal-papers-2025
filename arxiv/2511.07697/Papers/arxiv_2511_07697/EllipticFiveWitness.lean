module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.LeviEquivalences
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic

/-!
# Elliptic Quadric `Q^-(5, 2)` Thick Generalised Quadrangle Witness

Construction and verification of the finite thick generalised quadrangle `Q^-(5, 2)` of order
`(s, t) = (2, 4)` (`27` points, `45` lines, `3` points per line, `5` lines per point) over
`ZMod 2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Points are the `27` nonzero vectors in `Fin 6 → ZMod 2` satisfying the elliptic quadratic form
`x 0 * x 1 + x 2 * x 3 + x 4 ^ 2 + x 4 * x 5 + x 5 ^ 2 = 0`, and lines are the `45` totally
singular `2`-dimensional subspaces (triples `{a, b, c}` with `v_a + v_b = v_c` and
`B(v_a, v_b) = 0`), providing a concrete finite witness with `s < t`.

## Main declarations

- `Papers.arxiv_2511_07697.EllipticFivePoint`
- `Papers.arxiv_2511_07697.EllipticFiveLine`
- `Papers.arxiv_2511_07697.ellipticFiveMask`
- `Papers.arxiv_2511_07697.ellipticFiveVec`
- `Papers.arxiv_2511_07697.ellipticFiveQuad`
- `Papers.arxiv_2511_07697.ellipticFiveForm`
- `Papers.arxiv_2511_07697.ellipticFiveTriple`
- `Papers.arxiv_2511_07697.ellipticFiveInc`
- `Papers.arxiv_2511_07697.instMembershipEllipticFive`
- `Papers.arxiv_2511_07697.mem_ellipticFiveLine_iff`
- `Papers.arxiv_2511_07697.ellipticFiveQuad_eq_zero`
- `Papers.arxiv_2511_07697.ellipticFiveVec_ne_zero`
- `Papers.arxiv_2511_07697.ellipticFiveVec_injective`
- `Papers.arxiv_2511_07697.exists_ellipticFivePoint_of_quad_eq_zero`
- `Papers.arxiv_2511_07697.ellipticFiveTriple_spec`
- `Papers.arxiv_2511_07697.ellipticFiveInc_iff_mem_span`
- `Papers.arxiv_2511_07697.ellipticFiveForm_iff_collinear`
- `Papers.arxiv_2511_07697.isGeneralizedQuadrangle_ellipticFive`
- `Papers.arxiv_2511_07697.isThickGeneralizedPolygon_ellipticFive`
- `Papers.arxiv_2511_07697.pointCount_ellipticFive`
- `Papers.arxiv_2511_07697.lineCount_ellipticFive`
- `Papers.arxiv_2511_07697.hasPolygonOrder_ellipticFive`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Theorem `\label{main}` (lines 808–816): concrete finite witness for thick generalised
    quadrangles of order `(s, t)` satisfying `s < t`, realized by `Q^-(5, 2)` (`s = 2`, `t = 4`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section EllipticFiveData

/-- Point carrier of the elliptic quadric `Q^-(5, 2)` (`27` singular points in `PG(5, 2)`). -/
abbrev EllipticFivePoint : Type := Fin 27

/-- Line carrier of the elliptic quadric `Q^-(5, 2)` (`45` totally singular lines over
`ZMod 2`), wrapped as a structure for a dedicated `Membership` instance. -/
@[ext]
structure EllipticFiveLine where
  /-- Index of the totally singular line in `Fin 45`. -/
  idx : Fin 45
  deriving DecidableEq

/-- Bitmask lookup table for the `27` singular vectors of `Q^-(5, 2)` in `Fin 6 → ZMod 2`. -/
@[expose] def ellipticFiveMask (p : Fin 27) : ℕ :=
  match p.val with
  | 0 => 8 | 1 => 4 | 2 => 44 | 3 => 28 | 4 => 60
  | 5 => 2 | 6 => 10 | 7 => 6 | 8 => 46 | 9 => 30
  | 10 => 62 | 11 => 1 | 12 => 9 | 13 => 5 | 14 => 45
  | 15 => 29 | 16 => 61 | 17 => 35 | 18 => 19 | 19 => 51
  | 20 => 43 | 21 => 27 | 22 => 59 | 23 => 39 | 24 => 23
  | 25 => 55 | _ => 15

/-- Coordinate vector in `(Fin 6 → ZMod 2) \ {0}` associated to `p : Fin 27`. -/
@[expose] def ellipticFiveVec (p : Fin 27) (k : Fin 6) : ZMod 2 :=
  if Nat.testBit (ellipticFiveMask p) k.val then 1 else 0

/-- Elliptic quadratic form `x₀ x₁ + x₂ x₃ + x₄² + x₄ x₅ + x₅²` on `Fin 6 → ZMod 2`. -/
@[expose] def ellipticFiveQuad (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 * x 1 + x 2 * x 3 + x 4 * x 4 + x 4 * x 5 + x 5 * x 5

/-- Polar symplectic bilinear pairing test `B(u, v) = 0` associated to `Q^-(5, 2)`. -/
@[expose] def ellipticFiveForm (p q : Fin 27) : Bool :=
  let u := ellipticFiveVec p
  let v := ellipticFiveVec q
  u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 + u 4 * v 5 + u 5 * v 4 == 0

/-- Ordered point triple `(a, b, c)` forming the `l`-th totally singular line of `Q^-(5, 2)`. -/
@[expose] def ellipticFiveTriple (l : Fin 45) : Fin 27 × Fin 27 × Fin 27 :=
  match l.val with
  | 0 => (0, 5, 6) | 1 => (0, 11, 12) | 2 => (0, 17, 20)
  | 3 => (0, 18, 21) | 4 => (0, 19, 22) | 5 => (1, 5, 7)
  | 6 => (1, 11, 13) | 7 => (1, 17, 23) | 8 => (1, 18, 24)
  | 9 => (1, 19, 25) | 10 => (2, 5, 8) | 11 => (2, 11, 14)
  | 12 => (2, 17, 26) | 13 => (2, 21, 25) | 14 => (2, 22, 24)
  | 15 => (3, 5, 9) | 16 => (3, 11, 15) | 17 => (3, 18, 26)
  | 18 => (3, 20, 25) | 19 => (3, 22, 23) | 20 => (4, 5, 10)
  | 21 => (4, 11, 16) | 22 => (4, 19, 26) | 23 => (4, 20, 24)
  | 24 => (4, 21, 23) | 25 => (6, 13, 26) | 26 => (6, 14, 23)
  | 27 => (6, 15, 24) | 28 => (6, 16, 25) | 29 => (7, 12, 26)
  | 30 => (7, 14, 20) | 31 => (7, 15, 21) | 32 => (7, 16, 22)
  | 33 => (8, 12, 23) | 34 => (8, 13, 20) | 35 => (8, 15, 19)
  | 36 => (8, 16, 18) | 37 => (9, 12, 24) | 38 => (9, 13, 21)
  | 39 => (9, 14, 19) | 40 => (9, 16, 17) | 41 => (10, 12, 25)
  | 42 => (10, 13, 22) | 43 => (10, 14, 18) | _ => (10, 15, 17)

/-- Boolean point-line incidence test for `Q^-(5, 2)`. -/
@[expose] def ellipticFiveInc (p : Fin 27) (l : Fin 45) : Bool :=
  let (a, b, c) := ellipticFiveTriple l
  p == a || p == b || p == c

/-- Point-line incidence on `Q^-(5, 2)`. -/
instance instMembershipEllipticFive :
    Membership EllipticFivePoint EllipticFiveLine where
  mem l p := ellipticFiveInc p l.idx = true

/-- Explicit characterization of point-line incidence in `Q^-(5, 2)`. -/
@[simp, grind =] lemma mem_ellipticFiveLine_iff (p : EllipticFivePoint) (l : EllipticFiveLine) :
    p ∈ l ↔ ellipticFiveInc p l.idx = true := Iff.rfl

end EllipticFiveData

section GeometryVerification

/-- Every point vector `ellipticFiveVec p` is nonzero. -/
theorem ellipticFiveVec_ne_zero (p : EllipticFivePoint) : ellipticFiveVec p ≠ 0 := by
  have h : ∀ q : Fin 27, ∃ k : Fin 6, ellipticFiveVec q k ≠ 0 := by decide
  obtain ⟨k, hk⟩ := h p
  exact fun h0 ↦ hk (congrFun h0 k)

/-- Every point vector `ellipticFiveVec p` lies on the elliptic quadric `Q^-(5, 2)`. -/
theorem ellipticFiveQuad_eq_zero (p : EllipticFivePoint) :
    ellipticFiveQuad (ellipticFiveVec p) = 0 := by
  revert p; decide

/-- The coordinate map `ellipticFiveVec : Fin 27 → (Fin 6 → ZMod 2)` is injective. -/
theorem ellipticFiveVec_injective : Function.Injective ellipticFiveVec := by
  intro p q hpq
  have h : ∀ a b : Fin 27, (∀ k : Fin 6, ellipticFiveVec a k = ellipticFiveVec b k) →
      a = b := by decide
  exact h p q (congrFun hpq)

/-- Every nonzero singular vector of `Q^-(5, 2)` is represented by a unique
`EllipticFivePoint`. -/
theorem exists_ellipticFivePoint_of_quad_eq_zero {x : Fin 6 → ZMod 2} (hx0 : x ≠ 0)
    (hxQ : ellipticFiveQuad x = 0) : ∃! p : EllipticFivePoint, ellipticFiveVec p = x := by
  let vecOfMask : Fin 64 → Fin 6 → ZMod 2 := fun m k ↦
    if Nat.testBit m.val k.val then 1 else 0
  have hcover : ∀ m : Fin 64, m ≠ 0 → ellipticFiveQuad (vecOfMask m) = 0 →
      ∃ p : Fin 27, ∀ k : Fin 6, ellipticFiveVec p k = vecOfMask m k := by decide
  let mVal : ℕ :=
    (if x 0 = 1 then 1 else 0) + 2 * (if x 1 = 1 then 1 else 0) +
    4 * (if x 2 = 1 then 1 else 0) + 8 * (if x 3 = 1 then 1 else 0) +
    16 * (if x 4 = 1 then 1 else 0) + 32 * (if x 5 = 1 then 1 else 0)
  have hm_lt : mVal < 64 := by
    dsimp [mVal]
    split_ifs <;> omega
  let m : Fin 64 := ⟨mVal, hm_lt⟩
  have hbit : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : ZMod 2, ∀ k : Fin 6,
      (if Nat.testBit
          ((if b₀ = 1 then 1 else 0) + 2 * (if b₁ = 1 then 1 else 0) +
            4 * (if b₂ = 1 then 1 else 0) + 8 * (if b₃ = 1 then 1 else 0) +
            16 * (if b₄ = 1 then 1 else 0) + 32 * (if b₅ = 1 then 1 else 0)) k.val
       then (1 : ZMod 2) else 0) = ![b₀, b₁, b₂, b₃, b₄, b₅] k := by decide
  have hvec_eq : vecOfMask m = x := by
    ext k
    have hk := hbit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) k
    have hfin : ![x 0, x 1, x 2, x 3, x 4, x 5] k = x k := by fin_cases k <;> rfl
    exact hk.trans hfin
  have hm0 : m ≠ 0 := fun hm ↦ hx0 (by rw [← hvec_eq, hm]; decide)
  obtain ⟨p, hp⟩ := hcover m hm0 (by rwa [hvec_eq])
  exact ⟨p, (funext hp).trans hvec_eq,
    fun q hq ↦ ellipticFiveVec_injective (hq.trans ((funext hp).trans hvec_eq).symm)⟩

/-- Each line triple `(a, b, c)` consists of three distinct points with `v_a + v_b = v_c` and
orthogonal polar pairing `B(v_a, v_b) = 0`. -/
theorem ellipticFiveTriple_spec (l : EllipticFiveLine) :
    let (a, b, c) := ellipticFiveTriple l.idx
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ellipticFiveVec a + ellipticFiveVec b = ellipticFiveVec c ∧
    ellipticFiveForm a b = true := by
  rcases l with ⟨i⟩
  have h : ∀ j : Fin 45,
      let (a, b, c) := ellipticFiveTriple j
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ k : Fin 6, ellipticFiveVec a k + ellipticFiveVec b k = ellipticFiveVec c k) ∧
      ellipticFiveForm a b = true := by decide
  obtain ⟨hab, hac, hbc, hsum, hform⟩ := h i
  exact ⟨hab, hac, hbc, funext hsum, hform⟩

private lemma mem_triple_of_inc {p : Fin 27} {i : Fin 45} (h : ellipticFiveInc p i = true) :
    p = (ellipticFiveTriple i).1 ∨ p = (ellipticFiveTriple i).2.1 ∨
    p = (ellipticFiveTriple i).2.2 := by
  dsimp [ellipticFiveInc] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma inc_triple_one (i : Fin 45) :
    ellipticFiveInc (ellipticFiveTriple i).1 i = true := by
  dsimp [ellipticFiveInc]; simp

private lemma inc_triple_two (i : Fin 45) :
    ellipticFiveInc (ellipticFiveTriple i).2.1 i = true := by
  dsimp [ellipticFiveInc]; simp

private lemma inc_triple_three (i : Fin 45) :
    ellipticFiveInc (ellipticFiveTriple i).2.2 i = true := by
  dsimp [ellipticFiveInc]; simp

/-- Point-line incidence `p ∈ l` holds if and only if `ellipticFiveVec p` lies in the
`ZMod 2`-linear span of the first two points of `l`. -/
theorem ellipticFiveInc_iff_mem_span (p : EllipticFivePoint) (l : EllipticFiveLine) :
    p ∈ l ↔ ellipticFiveVec p ∈
      Submodule.span (ZMod 2)
        {ellipticFiveVec (ellipticFiveTriple l.idx).1,
         ellipticFiveVec (ellipticFiveTriple l.idx).2.1} := by
  have hsum : ellipticFiveVec (ellipticFiveTriple l.idx).1 +
      ellipticFiveVec (ellipticFiveTriple l.idx).2.1 =
      ellipticFiveVec (ellipticFiveTriple l.idx).2.2 :=
    (ellipticFiveTriple_spec l).2.2.2.1
  rw [mem_ellipticFiveLine_iff, Submodule.mem_span_pair]
  constructor
  · intro hp
    rcases mem_triple_of_inc hp with h1 | h2 | h3
    · exact ⟨1, 0, by rw [h1]; simp⟩
    · exact ⟨0, 1, by rw [h2]; simp⟩
    · exact ⟨1, 1, by rw [h3]; simpa using hsum⟩
  · rintro ⟨α, β, hcomb⟩
    have hZ2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hZ2 α with rfl | rfl <;> rcases hZ2 β with rfl | rfl
    · simp only [zero_smul, add_zero] at hcomb
      exact absurd hcomb.symm (ellipticFiveVec_ne_zero p)
    · simp only [zero_smul, one_smul, zero_add] at hcomb
      rw [ellipticFiveVec_injective hcomb.symm]
      exact inc_triple_two l.idx
    · simp only [one_smul, zero_smul, add_zero] at hcomb
      rw [ellipticFiveVec_injective hcomb.symm]
      exact inc_triple_one l.idx
    · simp only [one_smul] at hcomb
      rw [hsum] at hcomb
      rw [ellipticFiveVec_injective hcomb.symm]
      exact inc_triple_three l.idx

private def ellipticFivePointLines (p : Fin 27) :
    Fin 45 × Fin 45 × Fin 45 × Fin 45 × Fin 45 :=
  match p.val with
  | 0 => (0, 1, 2, 3, 4) | 1 => (5, 6, 7, 8, 9) | 2 => (10, 11, 12, 13, 14)
  | 3 => (15, 16, 17, 18, 19) | 4 => (20, 21, 22, 23, 24) | 5 => (0, 5, 10, 15, 20)
  | 6 => (0, 25, 26, 27, 28) | 7 => (5, 29, 30, 31, 32) | 8 => (10, 33, 34, 35, 36)
  | 9 => (15, 37, 38, 39, 40) | 10 => (20, 41, 42, 43, 44) | 11 => (1, 6, 11, 16, 21)
  | 12 => (1, 29, 33, 37, 41) | 13 => (6, 25, 34, 38, 42) | 14 => (11, 26, 30, 39, 43)
  | 15 => (16, 27, 31, 35, 44) | 16 => (21, 28, 32, 36, 40) | 17 => (2, 7, 12, 40, 44)
  | 18 => (3, 8, 17, 36, 43) | 19 => (4, 9, 22, 35, 39) | 20 => (2, 18, 23, 30, 34)
  | 21 => (3, 13, 24, 31, 38) | 22 => (4, 14, 19, 32, 42) | 23 => (7, 19, 24, 26, 33)
  | 24 => (8, 14, 23, 27, 37) | 25 => (9, 13, 18, 28, 41) | _ => (12, 17, 22, 25, 29)

/-- Two points of `Q^-(5, 2)` are collinear if and only if they are orthogonal with respect to
the polar bilinear form `ellipticFiveForm`. -/
theorem ellipticFiveForm_iff_collinear (p q : EllipticFivePoint) :
    ellipticFiveForm p q = true ↔ ∃ m : EllipticFiveLine, p ∈ m ∧ q ∈ m := by
  constructor
  · intro hpq
    have hfwd : ∀ a b : Fin 27, ellipticFiveForm a b = true →
        let ls := ellipticFivePointLines a
        (ellipticFiveInc a ls.1 = true ∧ ellipticFiveInc b ls.1 = true) ∨
        (ellipticFiveInc a ls.2.1 = true ∧ ellipticFiveInc b ls.2.1 = true) ∨
        (ellipticFiveInc a ls.2.2.1 = true ∧ ellipticFiveInc b ls.2.2.1 = true) ∨
        (ellipticFiveInc a ls.2.2.2.1 = true ∧ ellipticFiveInc b ls.2.2.2.1 = true) ∨
        (ellipticFiveInc a ls.2.2.2.2 = true ∧ ellipticFiveInc b ls.2.2.2.2 = true) := by
      intro a b hab; revert hab; fin_cases a <;> revert b <;> decide
    rcases hfwd p q hpq with h0 | h1 | h2 | h3 | h4
    · exact ⟨⟨(ellipticFivePointLines p).1⟩, h0⟩
    · exact ⟨⟨(ellipticFivePointLines p).2.1⟩, h1⟩
    · exact ⟨⟨(ellipticFivePointLines p).2.2.1⟩, h2⟩
    · exact ⟨⟨(ellipticFivePointLines p).2.2.2.1⟩, h3⟩
    · exact ⟨⟨(ellipticFivePointLines p).2.2.2.2⟩, h4⟩
  · rintro ⟨⟨i⟩, hpi, hqi⟩
    have hback : ∀ j : Fin 45,
        let (a, b, c) := ellipticFiveTriple j
        ellipticFiveForm a a = true ∧ ellipticFiveForm b b = true ∧
        ellipticFiveForm c c = true ∧ ellipticFiveForm a b = true ∧
        ellipticFiveForm b a = true ∧ ellipticFiveForm a c = true ∧
        ellipticFiveForm c a = true ∧ ellipticFiveForm b c = true ∧
        ellipticFiveForm c b = true := by decide
    obtain ⟨haa, hbb, hcc, hab, hba, hac, hca, hbc, hcb⟩ := hback i
    rcases mem_triple_of_inc hpi with rfl | rfl | rfl <;>
      rcases mem_triple_of_inc hqi with hq | hq | hq <;>
      rw [hq] <;>
      assumption

end GeometryVerification

section QuadrangleAndOrder

private def ellipticFiveLinesShareTwo (j₁ j₂ : Fin 45) : Bool :=
  let (a, b, c) := ellipticFiveTriple j₁
  (ellipticFiveInc a j₂ && ellipticFiveInc b j₂) ||
  (ellipticFiveInc a j₂ && ellipticFiveInc c j₂) ||
  (ellipticFiveInc b j₂ && ellipticFiveInc c j₂)

private lemma ellipticFiveForm_proj_count (x : Fin 27) (y : Fin 45)
    (hxy : ellipticFiveInc x y = false) :
    let (a, b, c) := ellipticFiveTriple y
    (if ellipticFiveForm x a then 1 else 0) + (if ellipticFiveForm x b then 1 else 0) +
      (if ellipticFiveForm x c then 1 else 0) = (1 : ℕ) := by
  revert hxy; fin_cases x <;> revert y <;> decide

/-- Positive witness: `Q^-(5, 2)` is a thick generalized quadrangle
(`IsGeneralizedQuadrangle`). -/
theorem isGeneralizedQuadrangle_ellipticFive :
    IsGeneralizedQuadrangle EllipticFivePoint EllipticFiveLine where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    rcases l₁ with ⟨i₁⟩; rcases l₂ with ⟨i₂⟩
    by_cases hi : i₁ = i₂
    · exact Or.inr (congrArg EllipticFiveLine.mk hi)
    left
    have hdisj : ∀ j₁ j₂ : Fin 45, j₁ ≠ j₂ → ellipticFiveLinesShareTwo j₁ j₂ = false := by
      intro j₁ j₂ hne; revert hne; fin_cases j₁ <;> revert j₂ <;> decide
    have hfalse := hdisj i₁ i₂ hi
    dsimp [ellipticFiveLinesShareTwo] at hfalse
    have h₁₁' : ellipticFiveInc p₁ i₁ = true := h₁₁
    have h₂₁' : ellipticFiveInc p₂ i₁ = true := h₂₁
    have h₁₂' : ellipticFiveInc p₁ i₂ = true := h₁₂
    have h₂₂' : ellipticFiveInc p₂ i₂ = true := h₂₂
    rcases mem_triple_of_inc h₁₁' with rfl | rfl | rfl <;>
      rcases mem_triple_of_inc h₂₁' with h2 | h2 | h2 <;>
      try exact h2.symm
    all_goals
      rw [h2] at h₂₂'
      simp [h₁₂', h₂₂'] at hfalse
  nonempty_points := ⟨0⟩
  existsUnique_proj {p l} hpl := by
    rcases l with ⟨i⟩
    have hnot : ellipticFiveInc p i = false := Bool.eq_false_iff.mpr hpl
    have hcnt := ellipticFiveForm_proj_count p i hnot
    dsimp only at hcnt
    have huniq : ∀ q : EllipticFivePoint, ellipticFiveInc q i = true →
        ellipticFiveForm p q = true → ∀ q' : EllipticFivePoint,
        ellipticFiveInc q' i = true → (∃ m : EllipticFiveLine, p ∈ m ∧ q' ∈ m) → q' = q := by
      intro q hqi hfq q' hq'i hcol'
      have hfq' := (ellipticFiveForm_iff_collinear p q').mpr hcol'
      rcases mem_triple_of_inc hqi with rfl | rfl | rfl <;>
        rcases mem_triple_of_inc hq'i with hq' | hq' | hq' <;>
        rw [hq'] at hfq' ⊢
      all_goals simp [hfq, hfq'] at hcnt
      all_goals omega
    cases hfa : ellipticFiveForm p (ellipticFiveTriple i).1 <;>
      cases hfb : ellipticFiveForm p (ellipticFiveTriple i).2.1 <;>
      cases hfc : ellipticFiveForm p (ellipticFiveTriple i).2.2 <;>
      simp only [hfa, hfb, hfc, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hcnt
    · exact absurd hcnt (by decide)
    · exact ⟨(ellipticFiveTriple i).2.2, ⟨inc_triple_three i,
        (ellipticFiveForm_iff_collinear p _).mp hfc⟩,
        fun q' ⟨hq'i, hcol'⟩ ↦ huniq _ (inc_triple_three i) hfc q' hq'i hcol'⟩
    · exact ⟨(ellipticFiveTriple i).2.1, ⟨inc_triple_two i,
        (ellipticFiveForm_iff_collinear p _).mp hfb⟩,
        fun q' ⟨hq'i, hcol'⟩ ↦ huniq _ (inc_triple_two i) hfb q' hq'i hcol'⟩
    · exact absurd hcnt (by decide)
    · exact ⟨(ellipticFiveTriple i).1, ⟨inc_triple_one i,
        (ellipticFiveForm_iff_collinear p _).mp hfa⟩,
        fun q' ⟨hq'i, hcol'⟩ ↦ huniq _ (inc_triple_one i) hfa q' hq'i hcol'⟩
    all_goals exact absurd hcnt (by decide)
  three_le_pointsOn l := by
    obtain ⟨hab, hac, hbc, -⟩ := ellipticFiveTriple_spec l
    exact ⟨(ellipticFiveTriple l.idx).1, (ellipticFiveTriple l.idx).2.1,
      (ellipticFiveTriple l.idx).2.2, inc_triple_one l.idx, inc_triple_two l.idx,
      inc_triple_three l.idx, hab, hac, hbc⟩
  three_le_linesThrough p := by
    have hcard : ((Finset.univ : Finset (Fin 45)).filter (ellipticFiveInc p ·)).card = 5 := by
      revert p; decide
    obtain ⟨i₁, i₂, i₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < ((Finset.univ : Finset (Fin 45)).filter
        (ellipticFiveInc p ·)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ h₃
    exact ⟨⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩, h₁, h₂, h₃,
      fun h ↦ h₁₂ (congrArg EllipticFiveLine.idx h),
      fun h ↦ h₁₃ (congrArg EllipticFiveLine.idx h),
      fun h ↦ h₂₃ (congrArg EllipticFiveLine.idx h)⟩

/-- `Q^-(5, 2)` is a thick generalised quadrangle in the sense of `IsThickGeneralizedPolygon`. -/
theorem isThickGeneralizedPolygon_ellipticFive :
    IsThickGeneralizedPolygon EllipticFivePoint EllipticFiveLine (2 * 2) := by
  let _ := isGeneralizedQuadrangle_ellipticFive
  let _ := IsGeneralizedQuadrangle.isGeneralizedPolygon_four
    (P := EllipticFivePoint) (L := EllipticFiveLine)
  exact IsThickGeneralizedPolygon.of_isGeneralizedPolygon

/-- Registered typeclass instance witnessing that `Q^-(5, 2)` is a thick generalised
quadrangle (`2 * 2 = 4`). -/
instance instIsThickGeneralizedPolygonEllipticFive :
    IsThickGeneralizedPolygon EllipticFivePoint EllipticFiveLine (2 * 2) :=
  isThickGeneralizedPolygon_ellipticFive

/-- Every line of `Q^-(5, 2)` contains exactly `3` points (`s = 2`). -/
theorem pointCount_ellipticFive (l : EllipticFiveLine) :
    pointCount EllipticFivePoint l = 3 := by
  let t := ellipticFiveTriple l.idx
  have hspec := ellipticFiveTriple_spec l
  have hab : t.1 ≠ t.2.1 := hspec.1
  have hac : t.1 ≠ t.2.2 := hspec.2.1
  have hbc : t.2.1 ≠ t.2.2 := hspec.2.2.1
  have heq : {p : EllipticFivePoint | p ∈ l} = {t.1, t.2.1, t.2.2} := by
    ext p
    rw [Set.mem_ofPred_eq, mem_ellipticFiveLine_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact mem_triple_of_inc
    · rintro (rfl | rfl | rfl)
      · exact inc_triple_one l.idx
      · exact inc_triple_two l.idx
      · exact inc_triple_three l.idx
  refine (Nat.card_coe_set_eq {p : EllipticFivePoint | p ∈ l}).trans ?_
  rw [heq, Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- Every point of `Q^-(5, 2)` lies on exactly `5` lines (`t = 4`). -/
theorem lineCount_ellipticFive (p : EllipticFivePoint) :
    lineCount EllipticFiveLine p = 5 := by
  let e : {l : EllipticFiveLine // p ∈ l} ≃ {i : Fin 45 // ellipticFiveInc p i = true} :=
    ⟨fun l ↦ ⟨l.1.idx, l.2⟩, fun i ↦ ⟨⟨i.1⟩, i.2⟩, fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  change Nat.card {l : EllipticFiveLine // p ∈ l} = 5
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (by decide : ∀ q : Fin 27,
    (Finset.univ.filter fun i : Fin 45 ↦ ellipticFiveInc q i = true).card = 5) p

/-- `Q^-(5, 2)` has polygon order `(2, 4)` (`3` points per line and `5` lines per point). -/
theorem hasPolygonOrder_ellipticFive :
    HasPolygonOrder EllipticFivePoint EllipticFiveLine 2 4 :=
  HasPolygonOrder.of_pointCount_eq_of_lineCount_eq pointCount_ellipticFive lineCount_ellipticFive

/-- Registered typeclass instance witnessing that `Q^-(5, 2)` has order `(2, 4)`. -/
instance instHasPolygonOrderEllipticFive :
    HasPolygonOrder EllipticFivePoint EllipticFiveLine 2 4 :=
  hasPolygonOrder_ellipticFive

end QuadrangleAndOrder

end Papers.arxiv_2511_07697
