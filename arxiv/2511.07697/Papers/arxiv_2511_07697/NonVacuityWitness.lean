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

public import Papers.arxiv_2511_07697.PolygonCodes
public import Papers.arxiv_2511_07697.EllipticFiveWitness
public import Papers.arxiv_2511_07697.ClassicalCodes
public import Papers.arxiv_2511_07697.RegularityWitness

/-!
# Concrete `W(2)`, `Q^-(5, 2)`, and Classical-Code Non-Vacuity Witnesses

Concrete finite generalised quadrangle and projective-space instantiations of Theorem `\label{main}`
(Section 3.2, `main.tex`, lines 806–849), Corollary
`\label{cor:embedded}` (lines 257–259), Theorem `\label{BS}` (lines 210–217), Theorem `\label{AK}`
(lines 245–247), and Theorem `\label{BoseBurton}` (lines 274–276) on `W(2)` (`s = t = 2`),
`Q^-(5, 2)` (`s = 2 < t = 4`), and `PG(2, 2)` over `ZMod 2` and `ZMod 3`, proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.nonvacuity_main_symplecticTwo_zmod2`: joint intended-domain
  non-vacuity witness on `W(2)` (`s = t = 2`) over `ZMod 2` (where `(2 : ZMod 2) = 0`).
- `Papers.arxiv_2511_07697.nonvacuity_main_symplecticTwo_zmod3`: joint intended-domain
  non-vacuity witness on `W(2)` (`s = t = 2`) over `ZMod 3`.
- `Papers.arxiv_2511_07697.nonvacuity_main_ellipticFive_zmod2`: joint intended-domain
  non-vacuity witness on `Q^-(5, 2)` (`s = 2 < t = 4`) over `ZMod 2`.
- `Papers.arxiv_2511_07697.nonvacuity_main_ellipticFive_zmod3`: joint intended-domain
  non-vacuity witness on `Q^-(5, 2)` (`s = 2 < t = 4`) over `ZMod 3`.
- `Papers.arxiv_2511_07697.nonvacuity_fullEmbedding_ellipticFive`: explicit `FullEmbedding` of
  `Q^-(5, 2)` into `PG(5, 2)` (`ℙ (ZMod 2) (Fin 6 → ZMod 2)`) and joint witness for
  `minDist_polygonCode_of_fullEmbedding`.
- `Papers.arxiv_2511_07697.nonvacuity_bagchiSastryAndClassical_witnesses`: joint non-vacuity
  witnesses for `bagchiSastry_dual_minDist`, `bagchiSastry_primal_minDist`,
  `boseBurton_equality_iff`, `assmusKey_projectivePlane`, and `assmusKey_projectiveSpace`.

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Theorem `\label{BS}` (lines 210–217), Theorem `\label{AK}` (lines 245–247), Corollary
    `\label{cor:embedded}` (lines 257–259), Theorem `\label{BoseBurton}` (lines 274–276), and
    Theorem `\label{main}` (lines 808–839).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section NonVacuityWitnesses

open scoped LinearAlgebra.Projectivization

private lemma isThickGeneralizedPolygon_symplecticTwo :
    IsThickGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) :=
  IsThickGeneralizedPolygon.of_isGeneralizedPolygon (n := 4)
    (hG := IsGeneralizedQuadrangle.isGeneralizedPolygon_four)

private lemma hasPolygonOrder_symplecticTwo :
    HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 := by
  apply HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
  · intro ⟨i⟩
    change Nat.card {p : Fin 15 // symplecticTwoInc p i = true} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide : ∀ j : Fin 15,
      (Finset.univ.filter fun p : Fin 15 ↦ symplecticTwoInc p j = true).card = 3) i
  · intro p
    let e : {l : SymplecticTwoLine // p ∈ l} ≃
        {i : Fin 15 // symplecticTwoInc p i = true} :=
      ⟨fun l ↦ ⟨l.1.idx, l.2⟩, fun i ↦ ⟨⟨i.1⟩, i.2⟩, fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    change Nat.card {l : SymplecticTwoLine // p ∈ l} = 3
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide : ∀ q : Fin 15,
      (Finset.univ.filter fun i : Fin 15 ↦ symplecticTwoInc q i = true).card = 3) p

/-- Joint intended-domain non-vacuity witness on `W(2)` (`m = 2`, `s = t = 2`) over `ZMod 2`:
applies `main_polygonCode_minWeight` unconditionally even though `(2 : ZMod 2) = 0`, exhibiting a
genuine weight-`3` codeword (`lineIndicator (ZMod 2) SymplecticTwoPoint ⟨0⟩`). -/
theorem nonvacuity_main_symplecticTwo_zmod2 :
    let c₀ : SymplecticTwoPoint → ZMod 2 :=
      lineIndicator (ZMod 2) SymplecticTwoPoint (⟨0⟩ : SymplecticTwoLine)
    IsThickGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) ∧
      HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 ∧
      c₀ ∈ polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine ∧
      hammingNorm c₀ = 2 + 1 ∧
      (polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine :
        Set (SymplecticTwoPoint → ZMod 2)).hammingMinDist = 2 + 1 ∧
      ∀ c ∈ polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine,
        hammingNorm c = 2 + 1 →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 - 1 ∧
          IsDistTrace SymplecticTwoPoint SymplecticTwoLine 2 d c.support ∧
          (2 < 2 → Odd d) := by
  let _ := isThickGeneralizedPolygon_symplecticTwo
  let _ := hasPolygonOrder_symplecticTwo
  have hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → altGeomSum (ZMod 2) 2 k ≠ 0 := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    rw [altGeomSum_succ, altGeomSum_zero]
    decide
  obtain ⟨hmin, hchar_thm⟩ :=
    main_polygonCode_minWeight (F := ZMod 2) (P := SymplecticTwoPoint)
      (L := SymplecticTwoLine) (m := 2) (s := 2) (t := 2) le_rfl hF
  refine ⟨isThickGeneralizedPolygon_symplecticTwo, hasPolygonOrder_symplecticTwo,
    lineIndicator_mem_polygonCode _, ?_, hmin, fun c hc hwt ↦ (hchar_thm c hc hwt).1⟩
  rw [← ncard_support_eq_hammingNorm, support_lineIndicator,
    HasPolygonOrder.ncard_pointsOn (s := 2) (t := 2) (⟨0⟩ : SymplecticTwoLine)]

/-- Joint intended-domain non-vacuity witness on `W(2)` (`m = 2`, `s = t = 2`) over `ZMod 3`:
applies `main_polygonCode_minWeight`, exhibiting a genuine weight-`3` codeword
(`lineIndicator (ZMod 3) SymplecticTwoPoint ⟨0⟩`). -/
theorem nonvacuity_main_symplecticTwo_zmod3 :
    let c₀ : SymplecticTwoPoint → ZMod 3 :=
      lineIndicator (ZMod 3) SymplecticTwoPoint (⟨0⟩ : SymplecticTwoLine)
    IsThickGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) ∧
      HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 ∧
      c₀ ∈ polygonCode (ZMod 3) SymplecticTwoPoint SymplecticTwoLine ∧
      hammingNorm c₀ = 2 + 1 ∧
      (polygonCode (ZMod 3) SymplecticTwoPoint SymplecticTwoLine :
        Set (SymplecticTwoPoint → ZMod 3)).hammingMinDist = 2 + 1 ∧
      ∀ c ∈ polygonCode (ZMod 3) SymplecticTwoPoint SymplecticTwoLine,
        hammingNorm c = 2 + 1 →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 - 1 ∧
          IsDistTrace SymplecticTwoPoint SymplecticTwoLine 2 d c.support ∧
          (2 < 2 → Odd d) := by
  let _ := isThickGeneralizedPolygon_symplecticTwo
  let _ := hasPolygonOrder_symplecticTwo
  have hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → altGeomSum (ZMod 3) 2 k ≠ 0 := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    rw [altGeomSum_succ, altGeomSum_zero]
    decide
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hmin, hchar_thm⟩ :=
    main_polygonCode_minWeight (F := ZMod 3) (P := SymplecticTwoPoint)
      (L := SymplecticTwoLine) (m := 2) (s := 2) (t := 2) le_rfl hF
  refine ⟨isThickGeneralizedPolygon_symplecticTwo, hasPolygonOrder_symplecticTwo,
    lineIndicator_mem_polygonCode _, ?_, hmin, fun c hc hwt ↦ (hchar_thm c hc hwt).1⟩
  rw [← ncard_support_eq_hammingNorm, support_lineIndicator,
    HasPolygonOrder.ncard_pointsOn (s := 2) (t := 2) (⟨0⟩ : SymplecticTwoLine)]

/-- Joint intended-domain non-vacuity witness on `Q^-(5, 2)` (`m = 2`, `s = 2 < t = 4`) over
`ZMod 2`: applies `main_polygonCode_minWeight`, showing that every weight-`3` codeword is a scalar
multiple of a line incidence vector. -/
theorem nonvacuity_main_ellipticFive_zmod2 :
    let c₀ : EllipticFivePoint → ZMod 2 :=
      lineIndicator (ZMod 2) EllipticFivePoint (⟨0⟩ : EllipticFiveLine)
    IsThickGeneralizedPolygon EllipticFivePoint EllipticFiveLine (2 * 2) ∧
      HasPolygonOrder EllipticFivePoint EllipticFiveLine 2 4 ∧
      c₀ ∈ polygonCode (ZMod 2) EllipticFivePoint EllipticFiveLine ∧
      hammingNorm c₀ = 2 + 1 ∧
      (polygonCode (ZMod 2) EllipticFivePoint EllipticFiveLine :
        Set (EllipticFivePoint → ZMod 2)).hammingMinDist = 2 + 1 ∧
      ∀ c ∈ polygonCode (ZMod 2) EllipticFivePoint EllipticFiveLine,
        hammingNorm c = 2 + 1 →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 - 1 ∧
          IsDistTrace EllipticFivePoint EllipticFiveLine 2 d c.support ∧ (2 < 4 → Odd d)) ∧
        (∃ (lam : ZMod 2) (l : EllipticFiveLine),
          lam ≠ 0 ∧ c = lam • lineIndicator (ZMod 2) EllipticFivePoint l) := by
  let _ := isThickGeneralizedPolygon_ellipticFive
  let _ := hasPolygonOrder_ellipticFive
  have hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → altGeomSum (ZMod 2) 2 k ≠ 0 := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    rw [altGeomSum_succ, altGeomSum_zero]
    decide
  obtain ⟨hmin, hline⟩ := main_polygonCode_minWeight (F := ZMod 2) (P := EllipticFivePoint)
    (L := EllipticFiveLine) (m := 2) (s := 2) (t := 4) (by decide) hF
  refine ⟨isThickGeneralizedPolygon_ellipticFive, hasPolygonOrder_ellipticFive,
    lineIndicator_mem_polygonCode _, ?_, hmin, fun c hc hwt ↦
    ⟨(hline c hc hwt).1, (hline c hc hwt).2 rfl (by decide)⟩⟩
  rw [← ncard_support_eq_hammingNorm, support_lineIndicator,
    HasPolygonOrder.ncard_pointsOn (s := 2) (t := 4) (⟨0⟩ : EllipticFiveLine)]

/-- Joint intended-domain non-vacuity witness on `Q^-(5, 2)` (`m = 2`, `s = 2 < t = 4`) over
`ZMod 3`: applies `main_polygonCode_minWeight`, exhibiting a genuine weight-`3` codeword
(`lineIndicator (ZMod 3) EllipticFivePoint ⟨0⟩`). -/
theorem nonvacuity_main_ellipticFive_zmod3 :
    let c₀ : EllipticFivePoint → ZMod 3 :=
      lineIndicator (ZMod 3) EllipticFivePoint (⟨0⟩ : EllipticFiveLine)
    IsThickGeneralizedPolygon EllipticFivePoint EllipticFiveLine (2 * 2) ∧
      HasPolygonOrder EllipticFivePoint EllipticFiveLine 2 4 ∧
      c₀ ∈ polygonCode (ZMod 3) EllipticFivePoint EllipticFiveLine ∧
      hammingNorm c₀ = 2 + 1 ∧
      (polygonCode (ZMod 3) EllipticFivePoint EllipticFiveLine :
        Set (EllipticFivePoint → ZMod 3)).hammingMinDist = 2 + 1 ∧
      ∀ c ∈ polygonCode (ZMod 3) EllipticFivePoint EllipticFiveLine,
        hammingNorm c = 2 + 1 →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 - 1 ∧
          IsDistTrace EllipticFivePoint EllipticFiveLine 2 d c.support ∧ (2 < 4 → Odd d)) ∧
        (∃ (lam : ZMod 3) (l : EllipticFiveLine),
          lam ≠ 0 ∧ c = lam • lineIndicator (ZMod 3) EllipticFivePoint l) := by
  let _ := isThickGeneralizedPolygon_ellipticFive
  let _ := hasPolygonOrder_ellipticFive
  have hF : ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → altGeomSum (ZMod 3) 2 k ≠ 0 := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this
    rw [altGeomSum_succ, altGeomSum_zero]
    decide
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hmin, hline⟩ := main_polygonCode_minWeight (F := ZMod 3) (P := EllipticFivePoint)
    (L := EllipticFiveLine) (m := 2) (s := 2) (t := 4) (by decide) hF
  refine ⟨isThickGeneralizedPolygon_ellipticFive, hasPolygonOrder_ellipticFive,
    lineIndicator_mem_polygonCode _, ?_, hmin, fun c hc hwt ↦
    ⟨(hline c hc hwt).1, (hline c hc hwt).2 rfl (by decide)⟩⟩
  rw [← ncard_support_eq_hammingNorm, support_lineIndicator,
    HasPolygonOrder.ncard_pointsOn (s := 2) (t := 4) (⟨0⟩ : EllipticFiveLine)]

private lemma zmod2_unit_val_eq_one (u : (ZMod 2)ˣ) : (u : ZMod 2) = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (u : ZMod 2) u.ne_zero

private lemma zmod2_mk_eq_mk_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk (ZMod 2) u hu = Projectivization.mk (ZMod 2) v hv ↔ u = v := by
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    have ha1 : a = 1 := Units.ext (zmod2_unit_val_eq_one a)
    rw [ha1, one_smul] at ha
    exact ha.symm
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

private noncomputable def ellipticFivePointMap :
    EllipticFivePoint ↪ ℙ (ZMod 2) (Fin 6 → ZMod 2) where
  toFun p := Projectivization.mk (ZMod 2) (ellipticFiveVec p) (ellipticFiveVec_ne_zero p)
  inj' _ _ h := ellipticFiveVec_injective ((zmod2_mk_eq_mk_iff _ _).mp h)

private noncomputable def ellipticFiveLineSubspace (l : EllipticFiveLine) :
    Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2) :=
  Projectivization.joinLine
    (ellipticFivePointMap (ellipticFiveTriple l.idx).1)
    (ellipticFivePointMap (ellipticFiveTriple l.idx).2.1)

private lemma ellipticFiveLineSubspace_eq_span (l : EllipticFiveLine) :
    (ellipticFiveLineSubspace l).submodule =
      Submodule.span (ZMod 2)
        {ellipticFiveVec (ellipticFiveTriple l.idx).1,
         ellipticFiveVec (ellipticFiveTriple l.idx).2.1} := by
  change (Projectivization.joinLine
    (Projectivization.mk (ZMod 2) (ellipticFiveVec (ellipticFiveTriple l.idx).1)
      (ellipticFiveVec_ne_zero _))
    (Projectivization.mk (ZMod 2) (ellipticFiveVec (ellipticFiveTriple l.idx).2.1)
      (ellipticFiveVec_ne_zero _))).submodule = _
  rw [Projectivization.submodule_joinLine, Projectivization.submodule_mk,
    Projectivization.submodule_mk, ← Submodule.span_union, Set.singleton_union]

private lemma ellipticFiveLineSubspace_finrank (l : EllipticFiveLine) :
    Module.finrank (ZMod 2) (ellipticFiveLineSubspace l).submodule = 2 :=
  Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
    (ellipticFivePointMap.injective.ne (ellipticFiveTriple_spec l).1)

private noncomputable def ellipticFiveFullEmbedding :
    FullEmbedding EllipticFivePoint EllipticFiveLine
      (ℙ (ZMod 2) (Fin 6 → ZMod 2)) (ProjectiveLine (ZMod 2) (Fin 6 → ZMod 2)) where
  pointMap := ellipticFivePointMap
  lineMap :=
    { toFun := fun l ↦ ⟨ellipticFiveLineSubspace l, ellipticFiveLineSubspace_finrank l⟩
      inj' := fun l₁ l₂ h ↦ by
        have hmem : ∀ (p : EllipticFivePoint) (l : EllipticFiveLine),
            ellipticFivePointMap p ∈ ellipticFiveLineSubspace l ↔ p ∈ l := fun p l ↦ by
          change Projectivization.mk (ZMod 2) (ellipticFiveVec p) (ellipticFiveVec_ne_zero p) ∈
            ellipticFiveLineSubspace l ↔ p ∈ l
          rw [← Projectivization.Subspace.mem_submodule_iff
            (ellipticFiveLineSubspace l) (ellipticFiveVec_ne_zero p),
            ellipticFiveLineSubspace_eq_span, ← ellipticFiveInc_iff_mem_span]
        let a₁ := (ellipticFiveTriple l₁.idx).1
        let b₁ := (ellipticFiveTriple l₁.idx).2.1
        have ha₁ : a₁ ∈ l₁ :=
          (ellipticFiveInc_iff_mem_span a₁ l₁).mpr (Submodule.subset_span (by simp [a₁]))
        have hb₁ : b₁ ∈ l₁ :=
          (ellipticFiveInc_iff_mem_span b₁ l₁).mpr (Submodule.subset_span (by simp [b₁]))
        have hval : ellipticFiveLineSubspace l₁ = ellipticFiveLineSubspace l₂ :=
          congrArg ProjectiveLine.val h
        have ha₂ : a₁ ∈ l₂ := (hmem a₁ l₂).mp (hval ▸ (hmem a₁ l₁).mpr ha₁)
        have hb₂ : b₁ ∈ l₂ := (hmem b₁ l₂).mp (hval ▸ (hmem b₁ l₁).mpr hb₁)
        let _ := isGeneralizedQuadrangle_ellipticFive
        exact (instPartialLinearOfNondegenerate (P := EllipticFivePoint)
          (L := EllipticFiveLine)).eq_of_ne_point
          (ellipticFiveTriple_spec l₁).1 ha₁ hb₁ ha₂ hb₂ }
  mem_iff {p l} := by
    change Projectivization.mk (ZMod 2) (ellipticFiveVec p) (ellipticFiveVec_ne_zero p) ∈
      ellipticFiveLineSubspace l ↔ p ∈ l
    rw [← Projectivization.Subspace.mem_submodule_iff
      (ellipticFiveLineSubspace l) (ellipticFiveVec_ne_zero p),
      ellipticFiveLineSubspace_eq_span, ← ellipticFiveInc_iff_mem_span]
  full {l pt} hpt := by
    change pt ∈ ellipticFiveLineSubspace l at hpt
    induction pt using Projectivization.ind with | h v hv =>
    have hv_mem : v ∈ Submodule.span (ZMod 2)
        {ellipticFiveVec (ellipticFiveTriple l.idx).1,
         ellipticFiveVec (ellipticFiveTriple l.idx).2.1} :=
      ellipticFiveLineSubspace_eq_span l ▸
        (Projectivization.Subspace.mem_submodule_iff (ellipticFiveLineSubspace l) hv).mpr hpt
    obtain ⟨α, β, hcomb⟩ := Submodule.mem_span_pair.mp hv_mem
    have hZ2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hZ2 α with rfl | rfl <;> rcases hZ2 β with rfl | rfl
    · simp only [zero_smul, add_zero] at hcomb
      exact absurd hcomb.symm hv
    · simp only [zero_smul, one_smul, zero_add] at hcomb
      exact ⟨(ellipticFiveTriple l.idx).2.1,
        (zmod2_mk_eq_mk_iff _ hv).mpr hcomb⟩
    · simp only [one_smul, zero_smul, add_zero] at hcomb
      exact ⟨(ellipticFiveTriple l.idx).1,
        (zmod2_mk_eq_mk_iff _ hv).mpr hcomb⟩
    · simp only [one_smul] at hcomb
      have hsum : ellipticFiveVec (ellipticFiveTriple l.idx).1 +
          ellipticFiveVec (ellipticFiveTriple l.idx).2.1 =
          ellipticFiveVec (ellipticFiveTriple l.idx).2.2 :=
        (ellipticFiveTriple_spec l).2.2.2.1
      rw [hsum] at hcomb
      exact ⟨(ellipticFiveTriple l.idx).2.2,
        (zmod2_mk_eq_mk_iff _ hv).mpr hcomb⟩

/-- Joint intended-domain non-vacuity witness for Corollary `\label{cor:embedded}`
(`minDist_polygonCode_of_fullEmbedding`): constructs an explicit `FullEmbedding` of `Q^-(5, 2)`
(`EllipticFivePoint`, `EllipticFiveLine`, weak generalised `4`-gon) into `PG(5, 2)`
(`ℙ (ZMod 2) (Fin 6 → ZMod 2)`) and verifies `hammingMinDist = Nat.card (ZMod 2) + 1 = 3`. -/
theorem nonvacuity_fullEmbedding_ellipticFive :
    IsWeakGeneralizedPolygon EllipticFivePoint EllipticFiveLine 4 ∧
      2 ≤ Module.finrank (ZMod 2) (Fin 6 → ZMod 2) ∧
      Nat.Prime 2 ∧
      2 ∣ Nat.card (ZMod 2) ∧
      Nonempty (FullEmbedding EllipticFivePoint EllipticFiveLine
        (ℙ (ZMod 2) (Fin 6 → ZMod 2)) (ProjectiveLine (ZMod 2) (Fin 6 → ZMod 2))) ∧
      (polygonCode (ZMod 2) EllipticFivePoint EllipticFiveLine :
        Set (EllipticFivePoint → ZMod 2)).hammingMinDist = Nat.card (ZMod 2) + 1 := by
  have hW : IsWeakGeneralizedPolygon EllipticFivePoint EllipticFiveLine 4 :=
    isThickGeneralizedPolygon_ellipticFive.toIsWeakGeneralizedPolygon
  have hV : 2 ≤ Module.finrank (ZMod 2) (Fin 6 → ZMod 2) := by
    rw [Module.finrank_fin_fun]
    decide
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpK : 2 ∣ Nat.card (ZMod 2) := by
    rw [Nat.card_zmod]
  have hmin := minDist_polygonCode_of_fullEmbedding (P := EllipticFivePoint)
    (L := EllipticFiveLine) (n := 4) (K := ZMod 2) (V := Fin 6 → ZMod 2)
    hV 2 hpK ellipticFiveFullEmbedding
  exact ⟨hW, hV, Nat.prime_two, hpK, ⟨ellipticFiveFullEmbedding⟩, hmin⟩

/-- Joint intended-domain non-vacuity witnesses for Theorem `\label{BS}`
(`bagchiSastry_dual_minDist` and `bagchiSastry_primal_minDist` on regular `W(2)`), Theorem
`\label{AK}` (`assmusKey_projectivePlane` on the Fano perp-plane of `W(2)` and
`assmusKey_projectiveSpace` on `PG(2, 2)`), and Theorem `\label{BoseBurton}`
(`boseBurton_equality_iff` on `PG(2, 2)`). -/
theorem nonvacuity_bagchiSastryAndClassical_witnesses :
    let _ : Fintype (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0) := Fintype.ofFinite _;
    let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _;
    (let dualC : Set (SymplecticTwoPoint → ZMod 2) :=
        (Submodule.euclideanDual (polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine) :
          Set (SymplecticTwoPoint → ZMod 2));
      IsRegularPolygon SymplecticTwoPoint SymplecticTwoLine 2 2 ∧
      dualC.hammingMinDist = 2 * ∑ j ∈ Finset.range 2, (2 : ℕ) ^ j ∧
      (polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine :
        Set (SymplecticTwoPoint → ZMod 2)).hammingMinDist = 2 + 1) ∧
    (∃ hPP : ProjectivePlane (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
        (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0),
      let _ := hPP;
      2 ∣ ProjectivePlane.order (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
        (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) ∧
      (polygonCode (ZMod 2) (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
        (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) :
        Set (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0 → ZMod 2)).hammingMinDist =
        ProjectivePlane.order (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
          (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) + 1) ∧
    (let L₀ : ProjectiveLine (ZMod 2) (Fin 3 → ZMod 2) :=
        ⟨Projectivization.joinLine
          (Projectivization.mk (ZMod 2) ![1, 0, 0] (by decide))
          (Projectivization.mk (ZMod 2) ![0, 1, 0] (by decide)),
         Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (by
           intro h
           have h0 := congrFun ((zmod2_mk_eq_mk_iff _ _).mp h) 0
           revert h0; decide)⟩;
      Projectivization.IsBlockingSet (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1)
        (L₀.val : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ∧
      (L₀.val : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))).ncard = Nat.card (ZMod 2) + 1 ∧
      (polygonCode (ZMod 2) (ℙ (ZMod 2) (Fin 3 → ZMod 2))
        (ProjectiveLine (ZMod 2) (Fin 3 → ZMod 2)) :
        Set (ℙ (ZMod 2) (Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist =
        Nat.card (ZMod 2) + 1) := by
  let _ : Fintype (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0) := Fintype.ofFinite _
  let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  classical
  let _ := isThickGeneralizedPolygon_symplecticTwo
  let _ := hasPolygonOrder_symplecticTwo
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hBS_dual := bagchiSastry_dual_minDist (F := ZMod 2) (P := SymplecticTwoPoint)
    (L := SymplecticTwoLine) (m := 2) (s := 2) (t := 2)
  have hBS_primal := bagchiSastry_primal_minDist (F := ZMod 2) (P := SymplecticTwoPoint)
    (L := SymplecticTwoLine) (m := 2) (s := 2) (t := 2)
  have hreg := isRegularPolygon_symplecticTwo
  obtain ⟨hPP⟩ := (isProjectivePoint_def 2 (0 : SymplecticTwoPoint)).mp
    exists_isProjectivePoint_symplecticTwo
  let _ := hPP
  have hFano_finL : Finite (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) := by
    have hfin_L : Finite SymplecticTwoLine :=
      Finite.of_injective SymplecticTwoLine.idx (fun ⟨a⟩ ⟨b⟩ h ↦ by cases h; rfl)
    have hfin_T : Finite {T : Set SymplecticTwoPoint // ∃ y : SymplecticTwoPoint,
        IsOpposite SymplecticTwoPoint SymplecticTwoLine (2 * 2) (Sum.inl 0) (Sum.inl y) ∧
        T = distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl y)} :=
      Subtype.finite
    let f : PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0 →
        SymplecticTwoLine ⊕ {T : Set SymplecticTwoPoint // ∃ y : SymplecticTwoPoint,
          IsOpposite SymplecticTwoPoint SymplecticTwoLine (2 * 2) (Sum.inl 0) (Sum.inl y) ∧
          T = distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl y)} :=
      fun
        | .ofIncidentLine l _ => Sum.inl l
        | .ofTrace T hT => Sum.inr ⟨T, hT⟩
    have hf : Function.Injective f := by
      rintro (⟨l₁, h₁⟩ | ⟨T₁, h₁⟩) (⟨l₂, h₂⟩ | ⟨T₂, h₂⟩) h
      · cases h; rfl
      · cases h
      · cases h
      · cases h; rfl
    exact Finite.of_injective f hf
  have hFano_ord : ProjectivePlane.order (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
      (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) = 2 := by
    have hcard_pts : Fintype.card (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0) = 7 := by
      have hcard_nat : Nat.card (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0) = 7 := by
        rw [Nat.card_coe_set_eq]
        have hset : pointBall SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl 0) =
            ↑(Finset.univ.filter fun q : Fin 15 ↦
              let u := symplecticTwoVec 0; let v := symplecticTwoVec q
              u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 == 0) := by
          ext q
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem_iff : q ∈ pointBall SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl 0) ↔
              ∃ l : SymplecticTwoLine, (0 : SymplecticTwoPoint) ∈ l ∧ q ∈ l := by
            have hW := isThickGeneralizedPolygon_symplecticTwo.toIsWeakGeneralizedPolygon
            rw [mem_pointBall_iff]
            constructor
            · rintro ⟨_, hed⟩
              by_cases hq0 : q = 0
              · subst hq0
                obtain ⟨l, _, hl, -⟩ := hW.two_le_linesThrough 0
                exact ⟨l, hl, hl⟩
              · have hconn := hW.connected_leviGraph
                obtain ⟨k, hk⟩ :=
                  even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed (ENat.natCast_lt_top _))
                rw [← (hconn _ _).coe_dist_eq_edist, show (2 : ℤ).toNat = 2 by decide,
                  Nat.cast_le] at hed
                have hne0 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).dist
                    (Sum.inl 0) (Sum.inl q) ≠ 0 :=
                  fun h0 ↦ hq0 (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0)).symm
                have hed2 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
                    (Sum.inl 0) (Sum.inl q) = 2 := by
                  rw [← (hconn _ _).coe_dist_eq_edist,
                    show (leviGraph SymplecticTwoPoint SymplecticTwoLine).dist
                      (Sum.inl 0) (Sum.inl q) = 2 by omega, Nat.cast_two]
                obtain ⟨u, hu₁, hu₂⟩ := (SimpleGraph.edist_eq_two_iff.mp hed2).2.2
                rw [SimpleGraph.mem_neighborSet] at hu₁ hu₂
                rcases u with r | l
                · exact False.elim (not_leviGraph_adj_inl_inl hu₁)
                · exact ⟨l, leviGraph_adj_inl_inr.mp hu₁, leviGraph_adj_inl_inr.mp hu₂⟩
            · rintro ⟨l, h0l, hql⟩
              exact ⟨by omega, (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr h0l)
                (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hql) .nil)).edist_le.trans
                (by simp)⟩
          rw [hmem_iff]
          have hdec : ∀ a b : Fin 15,
              (let u := symplecticTwoVec a; let v := symplecticTwoVec b
               u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 == 0) = true ↔
              ∃ i : Fin 15, symplecticTwoInc a i = true ∧ symplecticTwoInc b i = true := by
            intro a b; fin_cases a <;> revert b <;> decide
          exact ⟨fun ⟨l, hi⟩ ↦ (hdec 0 q).mpr ⟨l.idx, hi⟩,
            fun h ↦ let ⟨i, hi⟩ := (hdec 0 q).mp h; ⟨SymplecticTwoLine.mk i, hi⟩⟩
        rw [hset, Set.ncard_coe_finset]
        decide
      rwa [Nat.card_eq_fintype_card] at hcard_nat
    have hcard_pp := ProjectivePlane.card_points
      (P := PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
      (L := PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0)
    rw [hcard_pts] at hcard_pp
    nlinarith [ProjectivePlane.one_lt_order
      (P := PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
      (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0)]
  have hpq : 2 ∣ ProjectivePlane.order (PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
      (PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) := by
    rw [hFano_ord]
  have hAK_plane := (assmusKey_projectivePlane
    (P := PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
    (L := PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) 2 hpq).1
  have hV3 : 2 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [Module.finrank_fin_fun]
    decide
  have hpK2 : 2 ∣ Nat.card (ZMod 2) := by
    rw [Nat.card_zmod]
  have hAK_space := (assmusKey_projectiveSpace (K := ZMod 2) (V := Fin 3 → ZMod 2)
    hV3 2 hpK2).1
  let L₀ : ProjectiveLine (ZMod 2) (Fin 3 → ZMod 2) :=
    ⟨Projectivization.joinLine
      (Projectivization.mk (ZMod 2) ![1, 0, 0] (by decide))
      (Projectivization.mk (ZMod 2) ![0, 1, 0] (by decide)),
     Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (by
       intro h
       have h0 := congrFun ((zmod2_mk_eq_mk_iff _ _).mp h) 0
       revert h0; decide)⟩
  have hL₀_block : Projectivization.IsBlockingSet
      (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1)
      (L₀.val : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) := by
    apply Projectivization.isBlockingSet_subspace_of_le
    rw [L₀.finrank_eq_two, Module.finrank_fin_fun]
    omega
  have hL₀_card := (boseBurton_equality_iff hV3 hL₀_block).2.mpr ⟨L₀, rfl⟩
  exact ⟨⟨hreg, (hBS_dual.2.2 hreg).1, (hBS_primal.2 hreg).1⟩,
    ⟨hPP, hpq, hAK_plane⟩,
    ⟨hL₀_block, hL₀_card, hAK_space⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_07697
