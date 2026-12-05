module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "First-Order Axiom Systems
   $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance
   and Angle Function Symbols for Quantitative Euclidean Geometry", arXiv:2511.08494 (v1),
   https://arxiv.org/abs/2511.08494v1, DOI: https://doi.org/10.3390/math13213462. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08494.Syntax

/-!
# Axiom Systems `RCF`, `E_d`, `E_{da}`, `H_{da}`, `E_d^n`, and `E_{da}^n`

This module formalizes the real closed field axioms `RCF1`–`RCF17` (Appendix A), the geometric
axioms `D1`–`D7`, `D6'` (Section 2), `D6-n`, `D7-n` (Section 9), the angle axioms `A1`–`A4`
(Section 4), the hyperbolic axiom `D5-h` (Section 8), and the corresponding theories `edTheory`,
`edTheoryD6Prime`, `edaTheory`, `hdaTheory`, `ednTheory`, and `edanTheory`, together with
`@[simp]` realization characterizations.

## Main declarations

- `Papers.arxiv_2511_08494.rcf1Sentence` .. `rcf17Sentence`: axioms of real closed fields.
- `Papers.arxiv_2511_08494.d1Sentence` .. `d7Sentence`, `d6PrimeSentence`, `d6nSentence`,
  `d7nSentence`: geometric axioms of `E_d` and `E_d^n`.
- `Papers.arxiv_2511_08494.a1Sentence` .. `a4Sentence`, `d5hSentence`: `edaLang` axioms of
  `E_{da}` and `H_{da}`.
- `Papers.arxiv_2511_08494.edTheory`, `edTheoryD6Prime`, `edaTheory`, `hdaTheory`, `ednTheory`,
  `edanTheory`: multi-sorted first-order theories of the paper.
-/

public section

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

section RcfAxioms

/-- `RCF1`: associativity of `+`. -/
def rcf1Sentence : edLang.MSSentence :=
  .all .num (.all .num (.all .num
    (.equal (addTerm bv2 (addTerm bv1 bv0)) (addTerm (addTerm bv2 bv1) bv0))))

/-- `RCF2`: left additive identity `0 + x = x`. -/
def rcf2Sentence : edLang.MSSentence :=
  .all .num (.equal (addTerm zeroTerm bv0) bv0)

/-- `RCF3`: additive inverse `∀ x ∃ y, x + y = 0`. -/
def rcf3Sentence : edLang.MSSentence :=
  .all .num (.ex .num (.equal (addTerm bv1 bv0) zeroTerm))

/-- `RCF4`: commutativity of `+`. -/
def rcf4Sentence : edLang.MSSentence :=
  .all .num (.all .num (.equal (addTerm bv1 bv0) (addTerm bv0 bv1)))

/-- `RCF5`: right multiplicative identity `x · 1 = x`. -/
def rcf5Sentence : edLang.MSSentence :=
  .all .num (.equal (mulTerm bv0 oneTerm) bv0)

/-- `RCF6`: associativity of `·`. -/
def rcf6Sentence : edLang.MSSentence :=
  .all .num (.all .num (.all .num
    (.equal (mulTerm bv2 (mulTerm bv1 bv0)) (mulTerm (mulTerm bv2 bv1) bv0))))

/-- `RCF7`: commutativity of `·`. -/
def rcf7Sentence : edLang.MSSentence :=
  .all .num (.all .num (.equal (mulTerm bv1 bv0) (mulTerm bv0 bv1)))

/-- `RCF8`: multiplicative inverse `∀ x ∃ y, x ≠ 0 → x · y = 1`. -/
def rcf8Sentence : edLang.MSSentence :=
  .all .num (.ex .num ((∼(.equal bv1 zeroTerm)) ⟹ .equal (mulTerm bv1 bv0) oneTerm))

/-- `RCF9`: distributivity `x · (y + z) = x · y + x · z`. -/
def rcf9Sentence : edLang.MSSentence :=
  .all .num (.all .num (.all .num
    (.equal (mulTerm bv2 (addTerm bv1 bv0)) (addTerm (mulTerm bv2 bv1) (mulTerm bv2 bv0)))))

/-- `RCF10`: nontriviality `1 ≠ 0`. -/
def rcf10Sentence : edLang.MSSentence :=
  ∼(.equal oneTerm zeroTerm)

/-- `RCF11`: irreflexivity `∀ x, ¬(x < x)`. -/
def rcf11Sentence : edLang.MSSentence :=
  .all .num (∼(ltFml bv0 bv0))

/-- `RCF12`: asymmetry `∀ x y, x < y → ¬(y < x)`. -/
def rcf12Sentence : edLang.MSSentence :=
  .all .num (.all .num (ltFml bv1 bv0 ⟹ ∼(ltFml bv0 bv1)))

/-- `RCF13`: transitivity `∀ x y z, (x < y ∧ y < z) → x < z`. -/
def rcf13Sentence : edLang.MSSentence :=
  .all .num (.all .num (.all .num ((ltFml bv2 bv1 ⊓ ltFml bv1 bv0) ⟹ ltFml bv2 bv0)))

/-- `RCF14`: trichotomy `∀ x y, x < y ∨ y < x ∨ x = y`. -/
def rcf14Sentence : edLang.MSSentence :=
  .all .num (.all .num (ltFml bv1 bv0 ⊔ (ltFml bv0 bv1 ⊔ .equal bv1 bv0)))

/-- `RCF15`: additive monotonicity `∀ x y z, y < z → x + y < x + z`. -/
def rcf15Sentence : edLang.MSSentence :=
  .all .num (.all .num (.all .num
    (ltFml bv1 bv0 ⟹ ltFml (addTerm bv2 bv1) (addTerm bv2 bv0))))

/-- `RCF16`: positivity of product `∀ x y, (0 < x ∧ 0 < y) → 0 < x · y`. -/
def rcf16Sentence : edLang.MSSentence :=
  .all .num (.all .num
    ((ltFml zeroTerm bv1 ⊓ ltFml zeroTerm bv0) ⟹ ltFml zeroTerm (mulTerm bv1 bv0)))

/-- Lifts `x :: Γ` variable `x` to index `1` in `y :: x :: Γ`. -/
def liftPhiToXY {Γ : List GeomSort} :
    ∀ ⦃s : GeomSort⦄, BVar (.num :: Γ) s → BVar (.num :: .num :: Γ) s
  | _, .zero => .succ .zero
  | _, .succ u => .succ (.succ u)

/-- Lifts `y :: Γ` variable `y` to index `0` in `y :: x :: Γ`. -/
def liftPsiToXY {Γ : List GeomSort} :
    ∀ ⦃s : GeomSort⦄, BVar (.num :: Γ) s → BVar (.num :: .num :: Γ) s
  | _, .zero => .zero
  | _, .succ u => .succ (.succ u)

/-- Lifts `x :: Γ` variable `x` to index `1` in `y :: x :: z :: Γ`. -/
def liftPhiToZXY {Γ : List GeomSort} :
    ∀ ⦃s : GeomSort⦄, BVar (.num :: Γ) s → BVar (.num :: .num :: .num :: Γ) s
  | _, .zero => .succ .zero
  | _, .succ u => .succ (.succ (.succ u))

/-- Lifts `y :: Γ` variable `y` to index `0` in `y :: x :: z :: Γ`. -/
def liftPsiToZXY {Γ : List GeomSort} :
    ∀ ⦃s : GeomSort⦄, BVar (.num :: Γ) s → BVar (.num :: .num :: .num :: Γ) s
  | _, .zero => .zero
  | _, .succ u => .succ (.succ (.succ u))

/-- `RCF17`: first-order Dedekind completeness schema with arbitrary parameter context `Γ`. -/
def rcf17Sentence (Γ : List GeomSort)
    (Φ Ψ : edLang.MSBoundedFormula (fun _ ↦ Empty) (.num :: Γ)) : edLang.MSSentence :=
  let ant :=
    .all .num (.all .num
      ((Φ.renameBound liftPhiToXY ⊓ Ψ.renameBound liftPsiToXY) ⟹ ltFml bv1 bv0))
  let consq :=
    .ex .num (.all .num (.all .num
      ((Φ.renameBound liftPhiToZXY ⊓ Ψ.renameBound liftPsiToZXY) ⟹
        (leFml bv1 bv2 ⊓ leFml bv2 bv0))))
  allList Γ (ant ⟹ consq)

@[simp] lemma realize_rcf1Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf1Sentence) ↔ ∀ x y z : M .num, geomAdd x (geomAdd y z) = geomAdd (geomAdd x y) z := by
  rw [MSSentence.realize_iff]; simp [rcf1Sentence]

@[simp] lemma realize_rcf2Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf2Sentence) ↔ ∀ x : M .num, geomAdd geomZero x = x := by
  rw [MSSentence.realize_iff]; simp [rcf2Sentence]

@[simp] lemma realize_rcf3Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf3Sentence) ↔ ∀ x : M .num, ∃ y : M .num, geomAdd x y = geomZero := by
  rw [MSSentence.realize_iff]; simp [rcf3Sentence]

@[simp] lemma realize_rcf4Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf4Sentence) ↔ ∀ x y : M .num, geomAdd x y = geomAdd y x := by
  rw [MSSentence.realize_iff]; simp [rcf4Sentence]

@[simp] lemma realize_rcf5Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf5Sentence) ↔ ∀ x : M .num, geomMul x geomOne = x := by
  rw [MSSentence.realize_iff]; simp [rcf5Sentence]

@[simp] lemma realize_rcf6Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf6Sentence) ↔ ∀ x y z : M .num, geomMul x (geomMul y z) = geomMul (geomMul x y) z := by
  rw [MSSentence.realize_iff]; simp [rcf6Sentence]

@[simp] lemma realize_rcf7Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf7Sentence) ↔ ∀ x y : M .num, geomMul x y = geomMul y x := by
  rw [MSSentence.realize_iff]; simp [rcf7Sentence]

@[simp] lemma realize_rcf8Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf8Sentence) ↔ ∀ x : M .num, ∃ y : M .num, x ≠ geomZero → geomMul x y = geomOne := by
  rw [MSSentence.realize_iff]; simp [rcf8Sentence]

@[simp] lemma realize_rcf9Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf9Sentence) ↔
      ∀ x y z : M .num, geomMul x (geomAdd y z) = geomAdd (geomMul x y) (geomMul x z) := by
  rw [MSSentence.realize_iff]; simp [rcf9Sentence]

@[simp] lemma realize_rcf10Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf10Sentence) ↔ (geomOne (M := M) ≠ geomZero) := by
  rw [MSSentence.realize_iff]; simp [rcf10Sentence]

@[simp] lemma realize_rcf11Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf11Sentence) ↔ ∀ x : M .num, ¬ geomLt x x := by
  rw [MSSentence.realize_iff]; simp [rcf11Sentence]

@[simp] lemma realize_rcf12Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf12Sentence) ↔ ∀ x y : M .num, geomLt x y → ¬ geomLt y x := by
  rw [MSSentence.realize_iff]; simp [rcf12Sentence]

@[simp] lemma realize_rcf13Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf13Sentence) ↔ ∀ x y z : M .num, (geomLt x y ∧ geomLt y z) → geomLt x z := by
  rw [MSSentence.realize_iff]; simp [rcf13Sentence]

@[simp] lemma realize_rcf14Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf14Sentence) ↔ ∀ x y : M .num, geomLt x y ∨ geomLt y x ∨ x = y := by
  rw [MSSentence.realize_iff]; simp [rcf14Sentence]

@[simp] lemma realize_rcf15Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf15Sentence) ↔
      ∀ x y z : M .num, geomLt y z → geomLt (geomAdd x y) (geomAdd x z) := by
  rw [MSSentence.realize_iff]; simp [rcf15Sentence]

@[simp] lemma realize_rcf16Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ rcf16Sentence) ↔
      ∀ x y : M .num, (geomLt geomZero x ∧ geomLt geomZero y) → geomLt geomZero (geomMul x y) := by
  rw [MSSentence.realize_iff]; simp [rcf16Sentence]

@[simp] lemma realize_rcf17Sentence {M : GeomSort → Type*} [edLang.MSStructure M]
    (Γ : List GeomSort) (Φ Ψ : edLang.MSBoundedFormula (fun _ ↦ Empty) (.num :: Γ)) :
    (M ⊨ rcf17Sentence Γ Φ Ψ) ↔
      ∀ xs : ∀ ⦃s⦄, BVar Γ s → M s,
        (∀ x y : M .num,
          Φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x xs) →
          Ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons y xs) → geomLt x y) →
        ∃ z : M .num, ∀ x y : M .num,
          Φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x xs) →
          Ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons y xs) → geomLe x z ∧ geomLe z y := by
  rw [MSSentence.realize_iff, rcf17Sentence, realize_allList]
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_ex, MSBoundedFormula.realize_inf, realize_ltFml, realize_leFml,
    MSBoundedFormula.realize_renameBound]
  refine forall_congr' fun xs ↦ imp_congr ?_ (exists_congr fun z ↦ ?_)
  · simp only [and_imp, MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero]
    refine forall₂_congr fun x y ↦ ?_
    have h1 : (fun ⦃t⦄ (u : BVar (.num :: Γ) t) ↦
        BVar.cons y (BVar.cons x xs) (liftPhiToXY u)) = BVar.cons x xs := by
      funext t u; cases u <;> rfl
    have h2 : (fun ⦃t⦄ (u : BVar (.num :: Γ) t) ↦
        BVar.cons y (BVar.cons x xs) (liftPsiToXY u)) = BVar.cons y xs := by
      funext t u; cases u <;> rfl
    rw [h1, h2]
  · simp only [and_imp, MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero]
    refine forall₂_congr fun x y ↦ ?_
    have h1 : (fun ⦃t⦄ (u : BVar (.num :: Γ) t) ↦
        BVar.cons y (BVar.cons x (BVar.cons z xs)) (liftPhiToZXY u)) = BVar.cons x xs := by
      funext t u; cases u <;> rfl
    have h2 : (fun ⦃t⦄ (u : BVar (.num :: Γ) t) ↦
        BVar.cons y (BVar.cons x (BVar.cons z xs)) (liftPsiToZXY u)) = BVar.cons y xs := by
      funext t u; cases u <;> rfl
    rw [h1, h2]

end RcfAxioms

section GeometricAxioms

/-- `Axiom D1` (Nonnegativeness): `∀ a b, 0 ≤ d(a, b)`. -/
def d1Sentence : edLang.MSSentence :=
  .all .point (.all .point (leFml zeroTerm (dTerm bv1 bv0)))

/-- `Axiom D2` (Identity): `∀ a b, d(a, b) = 0 ↔ a = b`. -/
def d2Sentence : edLang.MSSentence :=
  .all .point (.all .point (.equal (dTerm bv1 bv0) zeroTerm ⇔ .equal bv1 bv0))

/-- `Axiom D3` (Symmetry): `∀ a b, d(a, b) = d(b, a)`. -/
def d3Sentence : edLang.MSSentence :=
  .all .point (.all .point (.equal (dTerm bv1 bv0) (dTerm bv0 bv1)))

/-- `Axiom D4` (Segment extension): `∀ a b x, 0 ≤ x → ∃ c, B(a, b, c) ∧ d(b, c) = x`. -/
def d4Sentence : edLang.MSSentence :=
  .all .point (.all .point (.all .num
    (leFml zeroTerm bv0 ⟹ .ex .point (betweenFml bv3 bv2 bv0 ⊓ .equal (dTerm bv2 bv0) bv1))))

/-- `Axiom D5` (Similarity): for `B(a, b', b)`, `B(a, c', c)`, and
`d(ab') · d(ac) = d(ac') · d(ab)`, we have `d(ab') · d(bc) = d(b'c') · d(ab)`. -/
def d5Sentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point
    ((betweenFml bv4 bv1 bv3 ⊓
      (betweenFml bv4 bv0 bv2 ⊓
        .equal (mulTerm (dTerm bv4 bv1) (dTerm bv4 bv2))
          (mulTerm (dTerm bv4 bv0) (dTerm bv4 bv3)))) ⟹
      .equal (mulTerm (dTerm bv4 bv1) (dTerm bv3 bv2))
        (mulTerm (dTerm bv1 bv0) (dTerm bv4 bv3)))))))

/-- `Axiom D6` (Dimension lower bound, at least 2): existence of a nondegenerate 2-simplex. -/
def d6Sentence : edLang.MSSentence :=
  .ex .point (.ex .point (.ex .point
    ((∼(.equal (dTerm bv2 bv1) zeroTerm)) ⊓
      (.equal (dTerm bv2 bv1) (dTerm bv2 bv0) ⊓ .equal (dTerm bv2 bv1) (dTerm bv1 bv0)))))

/-- `Axiom D7` (Dimension upper bound, at most 2): no nondegenerate 3-simplex. -/
def d7Sentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point
    ((.equal (dTerm bv3 bv2) (dTerm bv3 bv1) ⊓
      (.equal (dTerm bv3 bv2) (dTerm bv3 bv0) ⊓
        (.equal (dTerm bv3 bv2) (dTerm bv2 bv1) ⊓
          (.equal (dTerm bv3 bv2) (dTerm bv2 bv0) ⊓
            .equal (dTerm bv3 bv2) (dTerm bv1 bv0))))) ⟹
      .equal (dTerm bv3 bv2) zeroTerm))))

/-- `Axiom D6'` (Weaker non-collinear dimension lower bound). -/
def d6PrimeSentence : edLang.MSSentence :=
  .ex .point (.ex .point (.ex .point
    (ltFml (dTerm bv2 bv1) (addTerm (dTerm bv1 bv0) (dTerm bv0 bv2)) ⊓
      (ltFml (dTerm bv1 bv0) (addTerm (dTerm bv0 bv2) (dTerm bv2 bv1)) ⊓
        ltFml (dTerm bv0 bv2) (addTerm (dTerm bv2 bv1) (dTerm bv1 bv0))))))

@[simp] lemma realize_d1Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d1Sentence) ↔ ∀ a b : M .point, geomLe geomZero (geomDist a b) := by
  rw [MSSentence.realize_iff]; simp [d1Sentence]

@[simp] lemma realize_d2Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d2Sentence) ↔ ∀ a b : M .point, geomDist a b = geomZero ↔ a = b := by
  rw [MSSentence.realize_iff]; simp [d2Sentence]

@[simp] lemma realize_d3Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d3Sentence) ↔ ∀ a b : M .point, geomDist a b = geomDist b a := by
  rw [MSSentence.realize_iff]; simp [d3Sentence]

@[simp] lemma realize_d4Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d4Sentence) ↔
      ∀ (a b : M .point) (x : M .num), geomLe geomZero x →
        ∃ c : M .point, geomBetween a b c ∧ geomDist b c = x := by
  rw [MSSentence.realize_iff]; simp [d4Sentence]

@[simp] lemma realize_d5Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d5Sentence) ↔
      ∀ a b c b' c' : M .point,
        (geomBetween a b' b ∧ geomBetween a c' c ∧
          geomMul (geomDist a b') (geomDist a c) = geomMul (geomDist a c') (geomDist a b)) →
        geomMul (geomDist a b') (geomDist b c) = geomMul (geomDist b' c') (geomDist a b) := by
  rw [MSSentence.realize_iff]; simp [d5Sentence]

@[simp] lemma realize_d6Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d6Sentence) ↔
      ∃ p₀ p₁ p₂ : M .point,
        geomDist p₀ p₁ ≠ geomZero ∧ geomDist p₀ p₁ = geomDist p₀ p₂ ∧
          geomDist p₀ p₁ = geomDist p₁ p₂ := by
  rw [MSSentence.realize_iff]; simp [d6Sentence]

@[simp] lemma realize_d7Sentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d7Sentence) ↔
      ∀ p₀ p₁ p₂ p₃ : M .point,
        (geomDist p₀ p₁ = geomDist p₀ p₂ ∧ geomDist p₀ p₁ = geomDist p₀ p₃ ∧
          geomDist p₀ p₁ = geomDist p₁ p₂ ∧ geomDist p₀ p₁ = geomDist p₁ p₃ ∧
          geomDist p₀ p₁ = geomDist p₂ p₃) →
        geomDist p₀ p₁ = geomZero := by
  rw [MSSentence.realize_iff]; simp [d7Sentence]

@[simp] lemma realize_d6PrimeSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ d6PrimeSentence) ↔
      ∃ p₀ p₁ p₂ : M .point,
        geomLt (geomDist p₀ p₁) (geomAdd (geomDist p₁ p₂) (geomDist p₂ p₀)) ∧
        geomLt (geomDist p₁ p₂) (geomAdd (geomDist p₂ p₀) (geomDist p₀ p₁)) ∧
        geomLt (geomDist p₂ p₀) (geomAdd (geomDist p₀ p₁) (geomDist p₁ p₂)) := by
  rw [MSSentence.realize_iff]; simp [d6PrimeSentence]

section HigherDimensions

/-- Bound variable corresponding to index `i : Fin m` in a context of `m` point variables. -/
def ptBVar : ∀ {m : ℕ}, Fin m → BVar (List.replicate m GeomSort.point) GeomSort.point
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => BVar.zero
  | m + 1, ⟨i + 1, h⟩ => BVar.succ (ptBVar (m := m) ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- Point term corresponding to index `i : Fin m` in a context of `m` point variables. -/
def ptTerm {m : ℕ} (i : Fin m) :
    edLang.MSTerm (fun s ↦ (fun _ ↦ Empty) s ⊕ BVar (List.replicate m .point) s) .point :=
  .var (.inr (ptBVar i))

/-- Turns a tuple `p : Fin m → M .point` into a bound-variable assignment on
`List.replicate m .point`. -/
def pointTupleBVar {M : GeomSort → Type*} :
    ∀ {m : ℕ}, (Fin m → M .point) → ∀ ⦃s⦄, BVar (List.replicate m .point) s → M s
  | 0, _, _, v => nomatch v
  | _ + 1, p, _, .zero => p 0
  | _ + 1, p, _, .succ v => pointTupleBVar (fun i ↦ p i.succ) v

lemma pointTupleBVar_ptBVar {M : GeomSort → Type*} :
    ∀ {m : ℕ} (p : Fin m → M .point) (i : Fin m),
      pointTupleBVar p (ptBVar i) = p i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, p, ⟨i + 1, h⟩ => pointTupleBVar_ptBVar (fun k ↦ p k.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

lemma BVar.cons_pointTupleBVar {M : GeomSort → Type*} {m : ℕ}
    (a : M .point) (p : Fin m → M .point) :
    BVar.cons a (pointTupleBVar p) = pointTupleBVar (Fin.cons a p) := by
  funext s v; cases v <;> rfl

/-- Existential closure over `m` `.point` variables. -/
def exReplicate {α : GeomSort → Type*} :
    ∀ (m : ℕ), edLang.MSBoundedFormula α (List.replicate m .point) → edLang.MSFormula α
  | 0, φ => φ
  | m + 1, φ => exReplicate m (.ex .point φ)

/-- Universal closure over `m` `.point` variables. -/
def allReplicate {α : GeomSort → Type*} :
    ∀ (m : ℕ), edLang.MSBoundedFormula α (List.replicate m .point) → edLang.MSFormula α
  | 0, φ => φ
  | m + 1, φ => allReplicate m (.all .point φ)

lemma realize_allReplicate {M : GeomSort → Type*} [edLang.MSStructure M] {α : GeomSort → Type*}
    {v : ∀ s, α s → M s} :
    ∀ {m : ℕ} (φ : edLang.MSBoundedFormula α (List.replicate m .point)),
      MSBoundedFormula.Realize (allReplicate m φ) v BVar.elimNil ↔
        ∀ p : Fin m → M .point, φ.Realize v (pointTupleBVar p)
  | 0, φ => by
    refine ⟨fun h p ↦ ?_, fun h ↦ by
      simpa [allReplicate, BVar.eq_elimNil (pointTupleBVar (M := M) Fin.elim0)] using h Fin.elim0⟩
    rw [BVar.eq_elimNil (pointTupleBVar p)]
    exact h
  | m + 1, φ => by
    simp only [allReplicate, realize_allReplicate (.all .point φ), MSBoundedFormula.realize_all]
    refine ⟨fun h p ↦ ?_, fun h p a ↦ ?_⟩
    · rw [← Fin.cons_self_tail p, ← BVar.cons_pointTupleBVar]
      exact h (Fin.tail p) (p 0)
    · rw [BVar.cons_pointTupleBVar]
      exact h (Fin.cons a p)

lemma realize_exReplicate {M : GeomSort → Type*} [edLang.MSStructure M] {α : GeomSort → Type*}
    {v : ∀ s, α s → M s} :
    ∀ {m : ℕ} (φ : edLang.MSBoundedFormula α (List.replicate m .point)),
      MSBoundedFormula.Realize (exReplicate m φ) v BVar.elimNil ↔
        ∃ p : Fin m → M .point, φ.Realize v (pointTupleBVar p)
  | 0, φ => by
    refine ⟨fun h ↦ ⟨Fin.elim0, ?_⟩, fun ⟨p, hp⟩ ↦ ?_⟩
    · rwa [BVar.eq_elimNil (pointTupleBVar (M := M) Fin.elim0)]
    · rwa [BVar.eq_elimNil (pointTupleBVar p)] at hp
  | m + 1, φ => by
    simp only [exReplicate, realize_exReplicate (.ex .point φ), MSBoundedFormula.realize_ex]
    refine ⟨fun ⟨p, a, h⟩ ↦ ⟨Fin.cons a p, ?_⟩, fun ⟨p, h⟩ ↦ ⟨Fin.tail p, p 0, ?_⟩⟩
    · rwa [← BVar.cons_pointTupleBVar]
    · rw [BVar.cons_pointTupleBVar, Fin.cons_self_tail p]; exact h

/-- Finite conjunction over a list of bounded formulas. -/
def conjList {α : GeomSort → Type*} {Γ : List GeomSort} :
    List (edLang.MSBoundedFormula α Γ) → edLang.MSBoundedFormula α Γ
  | [] => ⊤
  | φ :: φs => φ ⊓ conjList φs

@[simp] lemma realize_conjList {M : GeomSort → Type*} [edLang.MSStructure M]
    {α : GeomSort → Type*} {Γ : List GeomSort} {v : ∀ s, α s → M s}
    {xs : ∀ ⦃s⦄, BVar Γ s → M s} :
    ∀ (fs : List (edLang.MSBoundedFormula α Γ)),
      (conjList fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs
  | [] => by simp [conjList]
  | φ :: φs => by simp [conjList, realize_conjList φs]

/-- Ordered pairs `(i, j)` of indices `i < j` in `Fin m`. -/
def pairsLt (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i ↦
    ((List.finRange m).filter (fun j ↦ decide (i < j))).map (i, ·)

@[simp] lemma mem_pairsLt {m : ℕ} (ij : Fin m × Fin m) :
    ij ∈ pairsLt m ↔ ij.1 < ij.2 := by
  simp only [pairsLt, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨j, hij, rfl⟩⟩; exact hij
  · intro hij; exact ⟨ij.1, ⟨ij.2, hij, by ext <;> rfl⟩⟩

/-- Formula asserting all pairs `i < j` in `m ≥ 2` points have equal distance `d(p₀, p₁)`. -/
def allEqDistPairs (m : ℕ) (hm : 2 ≤ m) :
    edLang.MSBoundedFormula (fun _ ↦ Empty) (List.replicate m .point) :=
  conjList ((pairsLt m).map fun ij ↦
    .equal (dTerm (ptTerm (⟨0, by omega⟩ : Fin m)) (ptTerm (⟨1, by omega⟩ : Fin m)))
      (dTerm (ptTerm ij.1) (ptTerm ij.2)))

/-- `Axiom D6-n` (`n ≥ 1`): there exists a nondegenerate `n`-dimensional regular simplex. -/
def d6nSentence (n : ℕ) : edLang.MSSentence :=
  if hn : 1 ≤ n then
    exReplicate (n + 1)
      ((∼(.equal
        (dTerm (ptTerm (⟨0, by omega⟩ : Fin (n + 1))) (ptTerm (⟨1, by omega⟩ : Fin (n + 1))))
        zeroTerm)) ⊓ allEqDistPairs (n + 1) (by omega))
  else ⊤

/-- `Axiom D7-n`: there is no nondegenerate `(n + 1)`-dimensional regular simplex. -/
def d7nSentence (n : ℕ) : edLang.MSSentence :=
  allReplicate (n + 2)
    (allEqDistPairs (n + 2) (by omega) ⟹
      .equal
        (dTerm (ptTerm (⟨0, by omega⟩ : Fin (n + 2))) (ptTerm (⟨1, by omega⟩ : Fin (n + 2))))
        zeroTerm)

@[simp] lemma realize_ptTerm {M : GeomSort → Type*} [edLang.MSStructure M] {m : ℕ}
    (v : ∀ s, (fun _ ↦ Empty) s → M s) (p : Fin m → M .point) (i : Fin m) :
    (ptTerm i).realize (fun s ↦ Sum.elim (v s) (@pointTupleBVar M m p s)) = p i :=
  pointTupleBVar_ptBVar p i

@[simp] lemma realize_d6nSentence {M : GeomSort → Type*} [edLang.MSStructure M]
    {n : ℕ} (hn : 1 ≤ n) :
    (M ⊨ d6nSentence n) ↔
      ∃ p : Fin (n + 1) → M .point,
        geomDist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) ≠ geomZero ∧
        ∀ i j : Fin (n + 1), i < j →
          geomDist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) = geomDist (p i) (p j) := by
  rw [MSSentence.realize_iff, d6nSentence]
  simp only [hn, ↓reduceDIte, realize_exReplicate]
  refine exists_congr fun p ↦ ?_
  simp only [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_not,
    MSBoundedFormula.realize_equal, realize_dTerm, realize_zeroTerm, realize_ptTerm,
    allEqDistPairs, realize_conjList, List.mem_map, forall_exists_index, and_imp,
    Prod.forall, mem_pairsLt]
  refine and_congr Iff.rfl
    ⟨fun h i j hij ↦ by simpa using h _ i j hij rfl, fun h _ i j hij heq ↦ ?_⟩
  subst heq
  simp only [MSBoundedFormula.realize_equal, realize_dTerm, realize_ptTerm]
  simpa using h i j hij

@[simp] lemma realize_d7nSentence {M : GeomSort → Type*} [edLang.MSStructure M] (n : ℕ) :
    (M ⊨ d7nSentence n) ↔
      ∀ p : Fin (n + 2) → M .point,
        (∀ i j : Fin (n + 2), i < j →
          geomDist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) = geomDist (p i) (p j)) →
        geomDist (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) = geomZero := by
  rw [MSSentence.realize_iff, d7nSentence, realize_allReplicate]
  refine forall_congr' fun p ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal, realize_dTerm,
    realize_zeroTerm, realize_ptTerm, allEqDistPairs, realize_conjList,
    List.mem_map, forall_exists_index, and_imp, Prod.forall, mem_pairsLt]
  refine imp_congr
    ⟨fun h i j hij ↦ by simpa using h _ i j hij rfl, fun h _ i j hij heq ↦ ?_⟩ Iff.rfl
  subst heq
  simp only [MSBoundedFormula.realize_equal, realize_dTerm, realize_ptTerm]
  simpa using h i j hij

end HigherDimensions

end GeometricAxioms

section AngleAxiomsAndTheories

/-- `Axiom A1` (Nonnegativeness of angle measure): `∀ p v q, 0 ≤ a(p, v, q)`. -/
def a1Sentence : edaLang.MSSentence :=
  let z : edaLang.MSTerm (fun s ↦ (fun _ ↦ Empty) s ⊕ BVar [.point, .point, .point] s) .num :=
    edToEda.onTerm (zeroTerm (α := fun _ ↦ Empty) (Γ := [.point, .point, .point]))
  .all .point (.all .point (.all .point
    (.rel (edToEda.onRelation EdRel.lt) (vec2 z (aTerm abv2 abv1 abv0)) ⊔
      .equal z (aTerm abv2 abv1 abv0))))

/-- `Axiom A2` (Congruent angles): `∠pvq ≡ ∠p'v'q' ↔ a(p, v, q) = a(p', v', q')`. -/
def a2Sentence : edaLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point (.all .point
    (edToEda.onBoundedFormula (angleCongFml bv5 bv4 bv3 bv2 bv1 bv0) ⇔
      .equal (aTerm abv5 abv4 abv3) (aTerm abv2 abv1 abv0)))))))

/-- `Axiom A3` (Addition of angles):
`∠pvq ≡ ∠pvt +̃ ∠tvq ↔ a(p, v, t) + a(t, v, q) = a(p, v, q)`. -/
def a3Sentence : edaLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point
    (edToEda.onBoundedFormula (angleAddCommonFml bv3 bv2 bv1 bv0) ⇔
      .equal (.func (edToEda.onFunction EdFunc.add) (vec2 (aTerm abv3 abv2 abv0)
        (aTerm abv0 abv2 abv1))) (aTerm abv3 abv2 abv1)))))

/-- `Axiom A4` (Straight angles): `B(p, v, q) ∧ p ≠ v ∧ q ≠ v ↔ a(p, v, q) = 180`. -/
def a4Sentence : edaLang.MSSentence :=
  .all .point (.all .point (.all .point
    ((edToEda.onBoundedFormula
        (betweenFml bv2 bv1 bv0 ⊓ ((∼(.equal bv2 bv1)) ⊓ (∼(.equal bv0 bv1))))) ⇔
      .equal (aTerm abv2 abv1 abv0)
        (edToEda.onTerm (natTerm (α := fun _ ↦ Empty) (Γ := [.point, .point, .point]) 180)))))

/-- `Axiom D5-h` (Hyperbolic `AAA → SSS`):
equal three pairs of angles implies congruent triangles. -/
def d5hSentence : edaLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point (.all .point
    ((.equal (aTerm abv5 abv4 abv3) (aTerm abv2 abv1 abv0) ⊓
      (.equal (aTerm abv4 abv3 abv5) (aTerm abv1 abv0 abv2) ⊓
        .equal (aTerm abv3 abv5 abv4) (aTerm abv0 abv2 abv1))) ⟹
      edToEda.onBoundedFormula (triCongFml bv5 bv4 bv3 bv2 bv1 bv0)))))))

@[simp] lemma realize_a1Sentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ a1Sentence) ↔
      let := edToEda.reduct M
      ∀ p v q : M .point, geomLe geomZero (geomAngle p v q) := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]
  simp only [a1Sentence, MSBoundedFormula.realize_all, MSBoundedFormula.realize_sup,
    MSBoundedFormula.realize_rel, MSBoundedFormula.realize_equal,
    LHom.realize_onTerm, realize_zeroTerm, realize_aTerm, geomLe_iff]
  refine forall₃_congr fun p v q ↦ or_congr ?_ ?_
  · rw [geomLt_iff, ← LHom.IsExpansionOn.map_onRelation (ϕ := edToEda) (M := M) EdRel.lt]
    refine iff_of_eq (congrArg (· ∈ _) ((vec2_eq_iff _ _).mpr ?_))
    simp
  · simp

@[simp] lemma realize_a2Sentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ a2Sentence) ↔
      let := edToEda.reduct M
      ∀ p v q p' v' q' : M .point, geomAngleCong p v q p' v' q' ↔
        geomAngle p v q = geomAngle p' v' q' := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]
  simp [a2Sentence]

@[simp] lemma realize_a3Sentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ a3Sentence) ↔
      let := edToEda.reduct M
      ∀ p v q t : M .point, geomAngleAddCommon p v q t ↔
        geomAdd (geomAngle p v t) (geomAngle t v q) = geomAngle p v q := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]
  simp only [a3Sentence, MSBoundedFormula.realize_all, MSBoundedFormula.realize_iff,
    LHom.realize_onBoundedFormula, realize_angleAddCommonFml, MSBoundedFormula.realize_equal,
    MSTerm.realize_func, realize_aTerm, LHom.IsExpansionOn.map_onFunction, MSTerm.realize_var,
    Sum.elim_inr, BVar.cons_succ, BVar.cons_zero]
  refine forall₄_congr fun p v q t ↦ iff_congr Iff.rfl (iff_of_eq ?_)
  congr 1; rw [geomAdd_def]; congr 1
  exact (vec2_eq_iff _ _).mpr ⟨by simp, by simp⟩

@[simp] lemma realize_a4Sentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ a4Sentence) ↔
      let := edToEda.reduct M
      ∀ p v q : M .point, (geomBetween p v q ∧ p ≠ v ∧ q ≠ v) ↔
        geomAngle p v q = geomNat (M := M) 180 := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]
  simp only [a4Sentence, MSBoundedFormula.realize_all, MSBoundedFormula.realize_iff,
    LHom.realize_onBoundedFormula, MSBoundedFormula.realize_inf, realize_betweenFml,
    MSBoundedFormula.realize_not, MSBoundedFormula.realize_equal, realize_aTerm,
    LHom.realize_onTerm, realize_natTerm, MSTerm.realize_var, Sum.elim_inr,
    BVar.cons_zero, BVar.cons_succ]

@[simp] lemma realize_d5hSentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ d5hSentence) ↔
      let := edToEda.reduct M
      ∀ a b c a' b' c' : M .point,
        (geomAngle a b c = geomAngle a' b' c' ∧
          geomAngle b c a = geomAngle b' c' a' ∧
          geomAngle c a b = geomAngle c' a' b') →
        geomTriCong a b c a' b' c' := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]
  simp [d5hSentence]

/-- The real closed field theory `RCF1`–`RCF17` inside `edLang`. -/
def rcfTheory : edLang.MSTheory :=
  { rcf1Sentence, rcf2Sentence, rcf3Sentence, rcf4Sentence, rcf5Sentence, rcf6Sentence,
    rcf7Sentence, rcf8Sentence, rcf9Sentence, rcf10Sentence, rcf11Sentence, rcf12Sentence,
    rcf13Sentence, rcf14Sentence, rcf15Sentence, rcf16Sentence } ∪
    { φ | ∃ (Γ : List GeomSort) (Φ Ψ : edLang.MSBoundedFormula (fun _ ↦ Empty) (.num :: Γ)),
      φ = rcf17Sentence Γ Φ Ψ }

/-- Core plane geometric axioms `D1`–`D5`. -/
def edBaseGeomTheory : edLang.MSTheory :=
  { d1Sentence, d2Sentence, d3Sentence, d4Sentence, d5Sentence }

/-- The plane quantitative Euclidean geometry theory `E_d` (`RCF1`–`RCF17`, `D1`–`D7`). -/
def edTheory : edLang.MSTheory :=
  rcfTheory ∪ edBaseGeomTheory ∪ { d6Sentence, d7Sentence }

/-- Variant `E_d'` with `D6` replaced by `D6'`. -/
def edTheoryD6Prime : edLang.MSTheory :=
  rcfTheory ∪ edBaseGeomTheory ∪ { d6PrimeSentence, d7Sentence }

/-- Angle axioms `A1`–`A4` of `E_{da}`. -/
def edaAngleTheory : edaLang.MSTheory :=
  { a1Sentence, a2Sentence, a3Sentence, a4Sentence }

/-- The theory `E_{da}` extending `E_d` with `A1`–`A4`. -/
def edaTheory : edaLang.MSTheory :=
  edToEda.onTheory edTheory ∪ edaAngleTheory

/-- The hyperbolic theory `H_{da}` replacing `D5` by `D5-h`. -/
def hdaTheory : edaLang.MSTheory :=
  edToEda.onTheory (rcfTheory ∪ { d1Sentence, d2Sentence, d3Sentence, d4Sentence, d6Sentence,
    d7Sentence }) ∪ { d5hSentence } ∪ edaAngleTheory

/-- Higher-dimensional Euclidean geometry `E_d^n`. -/
def ednTheory (n : ℕ) : edLang.MSTheory :=
  rcfTheory ∪ edBaseGeomTheory ∪ { d6nSentence n, d7nSentence n }

/-- Higher-dimensional `E_{da}^n` extending `E_d^n` with `A1`–`A4`. -/
def edanTheory (n : ℕ) : edaLang.MSTheory :=
  edToEda.onTheory (ednTheory n) ∪ edaAngleTheory

lemma rcf2_mem_rcfTheory : rcf2Sentence ∈ rcfTheory := by simp [rcfTheory]

lemma rcfTheory_subset_edTheory : rcfTheory ⊆ edTheory := fun _ h ↦ .inl (.inl h)

lemma d1_mem_edTheory : d1Sentence ∈ edTheory := by simp [edTheory, edBaseGeomTheory]
lemma d2_mem_edTheory : d2Sentence ∈ edTheory := by simp [edTheory, edBaseGeomTheory]
lemma d3_mem_edTheory : d3Sentence ∈ edTheory := by simp [edTheory, edBaseGeomTheory]
lemma d4_mem_edTheory : d4Sentence ∈ edTheory := by simp [edTheory, edBaseGeomTheory]
lemma d5_mem_edTheory : d5Sentence ∈ edTheory := by simp [edTheory, edBaseGeomTheory]
lemma d6_mem_edTheory : d6Sentence ∈ edTheory := by simp [edTheory]
lemma d7_mem_edTheory : d7Sentence ∈ edTheory := by simp [edTheory]

private lemma models_rcfBasePair_iff {M : GeomSort → Type*} [edLang.MSStructure M]
    (s₁ s₂ : edLang.MSSentence) :
    M ⊨ (rcfTheory ∪ edBaseGeomTheory ∪ { s₁, s₂ }) ↔
      M ⊨ rcfTheory ∧ M ⊨ d1Sentence ∧ M ⊨ d2Sentence ∧ M ⊨ d3Sentence ∧
        M ⊨ d4Sentence ∧ M ⊨ d5Sentence ∧ M ⊨ s₁ ∧ M ⊨ s₂ := by
  rw [edBaseGeomTheory, MSTheory.models_union, MSTheory.models_union]
  simp only [MSTheory.models_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hrcf, hbase⟩, hdim⟩
    exact ⟨fun φ hφ ↦ hrcf φ hφ, hbase _ (Or.inl rfl),
      hbase _ (Or.inr (Or.inl rfl)), hbase _ (Or.inr (Or.inr (Or.inl rfl))),
      hbase _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hbase _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      hdim _ (Or.inl rfl), hdim _ (Or.inr rfl)⟩
  · rintro ⟨hrcf, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨fun φ hφ ↦ hrcf φ hφ, ?_⟩, ?_⟩
    · rintro φ (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · rintro φ (rfl | rfl) <;> assumption

lemma models_edTheory_iff {M : GeomSort → Type*} [edLang.MSStructure M] :
    M ⊨ edTheory ↔
      M ⊨ rcfTheory ∧ M ⊨ d1Sentence ∧ M ⊨ d2Sentence ∧ M ⊨ d3Sentence ∧
        M ⊨ d4Sentence ∧ M ⊨ d5Sentence ∧ M ⊨ d6Sentence ∧ M ⊨ d7Sentence :=
  models_rcfBasePair_iff d6Sentence d7Sentence

lemma models_edTheoryD6Prime_iff {M : GeomSort → Type*} [edLang.MSStructure M] :
    M ⊨ edTheoryD6Prime ↔
      M ⊨ rcfTheory ∧ M ⊨ d1Sentence ∧ M ⊨ d2Sentence ∧ M ⊨ d3Sentence ∧
        M ⊨ d4Sentence ∧ M ⊨ d5Sentence ∧ M ⊨ d6PrimeSentence ∧ M ⊨ d7Sentence :=
  models_rcfBasePair_iff d6PrimeSentence d7Sentence

lemma models_edaTheory_iff {M : GeomSort → Type*} [edaLang.MSStructure M] :
    M ⊨ edaTheory ↔
      (let := edToEda.reduct M; M ⊨ edTheory) ∧
        M ⊨ a1Sentence ∧ M ⊨ a2Sentence ∧ M ⊨ a3Sentence ∧ M ⊨ a4Sentence := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [edaTheory, edaAngleTheory, MSTheory.models_union, LHom.models_onTheory]
  simp only [MSTheory.models_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hed, hang⟩ ↦ ⟨hed, hang _ (Or.inl rfl), hang _ (Or.inr (Or.inl rfl)),
    hang _ (Or.inr (Or.inr (Or.inl rfl))), hang _ (Or.inr (Or.inr (Or.inr rfl)))⟩,
    fun ⟨hed, h1, h2, h3, h4⟩ ↦ ⟨hed, ?_⟩⟩
  rintro φ (rfl | rfl | rfl | rfl) <;> assumption

lemma models_hdaTheory_iff {M : GeomSort → Type*} [edaLang.MSStructure M] :
    M ⊨ hdaTheory ↔
      (let := edToEda.reduct M;
        M ⊨ rcfTheory ∧ M ⊨ d1Sentence ∧ M ⊨ d2Sentence ∧ M ⊨ d3Sentence ∧
          M ⊨ d4Sentence ∧ M ⊨ d6Sentence ∧ M ⊨ d7Sentence) ∧
        M ⊨ d5hSentence ∧ M ⊨ a1Sentence ∧ M ⊨ a2Sentence ∧ M ⊨ a3Sentence ∧ M ⊨ a4Sentence := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [hdaTheory, edaAngleTheory, MSTheory.models_union, MSTheory.models_union, LHom.models_onTheory]
  simp only [MSTheory.models_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨hmain, hd5h⟩, hang⟩
    refine ⟨⟨fun φ hφ ↦ hmain φ (.inl hφ),
      hmain _ (.inr (Or.inl rfl)), hmain _ (.inr (Or.inr (Or.inl rfl))),
      hmain _ (.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hmain _ (.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      hmain _ (.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      hmain _ (.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩,
      hd5h _ rfl, hang _ (Or.inl rfl), hang _ (Or.inr (Or.inl rfl)),
      hang _ (Or.inr (Or.inr (Or.inl rfl))), hang _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨⟨hrcf, h1, h2, h3, h4, h6, h7⟩, hd5h, ha1, ha2, ha3, ha4⟩
    refine ⟨⟨MSTheory.models_union.mpr ⟨hrcf, ?_⟩, ?_⟩, ?_⟩
    · rintro φ (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
    · rintro φ rfl; exact hd5h
    · rintro φ (rfl | rfl | rfl | rfl) <;> assumption

lemma models_ednTheory_iff {M : GeomSort → Type*} [edLang.MSStructure M] (n : ℕ) :
    M ⊨ ednTheory n ↔
      M ⊨ rcfTheory ∧ M ⊨ d1Sentence ∧ M ⊨ d2Sentence ∧ M ⊨ d3Sentence ∧
        M ⊨ d4Sentence ∧ M ⊨ d5Sentence ∧ M ⊨ d6nSentence n ∧ M ⊨ d7nSentence n :=
  models_rcfBasePair_iff (d6nSentence n) (d7nSentence n)

lemma models_edanTheory_iff {M : GeomSort → Type*} [edaLang.MSStructure M] (n : ℕ) :
    M ⊨ edanTheory n ↔
      (let := edToEda.reduct M; M ⊨ ednTheory n) ∧
        M ⊨ a1Sentence ∧ M ⊨ a2Sentence ∧ M ⊨ a3Sentence ∧ M ⊨ a4Sentence := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [edanTheory, edaAngleTheory, MSTheory.models_union, LHom.models_onTheory]
  simp only [MSTheory.models_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hed, hang⟩ ↦ ⟨hed, hang _ (Or.inl rfl), hang _ (Or.inr (Or.inl rfl)),
    hang _ (Or.inr (Or.inr (Or.inl rfl))), hang _ (Or.inr (Or.inr (Or.inr rfl)))⟩,
    fun ⟨hed, h1, h2, h3, h4⟩ ↦ ⟨hed, ?_⟩⟩
  rintro φ (rfl | rfl | rfl | rfl) <;> assumption

end AngleAxiomsAndTheories

end Papers.arxiv_2511_08494
