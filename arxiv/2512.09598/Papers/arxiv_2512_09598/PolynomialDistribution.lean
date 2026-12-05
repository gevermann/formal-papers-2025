module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Alweiss, Matthew Bowen, Marcin Sabok,
   "Sums, products, and exponents in two-colorings of the naturals", arXiv:2512.09598,
   https://arxiv.org/abs/2512.09598. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09598.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distribution Among Polynomials and First Proof of the Monochromatic Sum-Product Theorem

This module formalizes Section 3.1 of the paper under standard Lean axioms:

1. **Piecewise-syndetic dichotomy and common polynomial step size**: `claim_c1` shows that if one
   color class in a binary cover of `ℕ+` is not additively piecewise syndetic, then the other
   color contains `{x, y, x * y, x + p(y) : p ∈ P}` for every finite `P ⊆ x ℤ[x]`;
   `claim_common_step_size` uses the bounded `IP_n*` polynomial van der Waerden theorem to obtain
   a common step size `d` with `a₀ + P(d) ⊆ R` and `a₁ + P(d) ⊆ B`.
2. **Literal Claim 3.5 counterexample (`not_claim_c3_literal`)**: Using the literal monomial set
   `monoPolyFinset k K`, we construct for `k = 4` and every `K ≥ 1` a disjoint two-coloring of
   `ℕ+` in which both colors are additively syndetic and contain shifted copies `a₀ + P(d)` and
   `a₁ + P(d)`, while both `ClaimC2Condition` and monochromatic `{i * e, i * e^2 : 1 ≤ i ≤ 9}`
   for `e ∈ P(d)` fail simultaneously.
3. **Sharp repair and first proof of Theorem 1.2**: `claim_c2_repaired` supplies the direct
   three-case argument (Claim 3.4 `\label{c2}`) with the standing shift assumptions and required
   scalar multiples and two-term sums `C i * r + C j * p`, `claim_c3_repaired` establishes the
   monochromatic `{i * e, i * e^2 : 1 ≤ i ≤ 2k + 1}` configuration on
   `repairedPolyFinset k (reqPowerLen (2 * k + 1))` (Claim 3.5 `\label{c3}`), and
   `theorem_t1_first_proof` combines these to prove that every two-coloring of `ℕ+` contains a
   monochromatic `{x, y, x * y, x + i * y : i ≤ k}`.
-/

public section

namespace Papers.arxiv_2512_09598

open scoped Pointwise

/-! ### Claims 3.1 and 3.2: Dichotomy and Common Step Size -/

private theorem claim_c1_aux {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    {P : Finset (Polynomial ℤ)} (hR : ¬ R.IsAddPiecewiseSyndeticSet) :
    IsZeroConstIntPoly P → ∃ x y : ℕ+, ContainsFullIntPolyPattern P B x y := by
  intro _
  classical
  have hR_not_syn : ¬ R.IsAddSyndeticSet :=
    fun hsyn ↦ hR hsyn.isAddPiecewiseSyndeticSet
  have hRc_thick : Rᶜ.IsAddThickSet :=
    Set.isAddThickSet_iff_not_isAddSyndeticSet_compl.mpr (by rwa [_root_.compl_compl])
  have hRc_sub : Rᶜ ⊆ B := fun z hzR ↦ by
    have hz : z ∈ R ∪ B := hcov.symm ▸ Set.mem_univ z
    exact hz.resolve_left hzR
  have hB_thick : B.IsAddThickSet := hRc_thick.mono hRc_sub
  obtain ⟨y, hyB, -⟩ :=
    (isAddThickSet_iff_exists_mem_add_subset (Γ := ℕ+) (T := B)).mp hB_thick ∅
  let A : Set ℕ+ := {a ∈ B | ∀ p ∈ P, a ∈ intPolyShiftPreimage p y B}
  have hA_thick : A.IsAddThickSet := by
    rw [Set.isAddThickSet_iff]
    intro F
    let M : ℕ := P.sup (fun p ↦ (-p.eval ((y : ℕ) : ℤ)).toNat) + 1
    let m : ℕ+ := ⟨M, Nat.succ_pos _⟩
    have hm_pos : ∀ p ∈ P, 0 < ((m : ℕ) : ℤ) + p.eval ((y : ℕ) : ℤ) := by
      intro p hp
      have hle : (-p.eval ((y : ℕ) : ℤ)).toNat ≤
          P.sup (fun q ↦ (-q.eval ((y : ℕ) : ℤ)).toNat) :=
        Finset.le_sup (f := fun q ↦ (-q.eval ((y : ℕ) : ℤ)).toNat) hp
      have hlt : (-p.eval ((y : ℕ) : ℤ)).toNat < M := Nat.lt_succ_of_le hle
      have hleZ : -p.eval ((y : ℕ) : ℤ) ≤ ((-p.eval ((y : ℕ) : ℤ)).toNat : ℤ) :=
        Int.self_le_toNat _
      have hltZ : ((-p.eval ((y : ℕ) : ℤ)).toNat : ℤ) < (M : ℤ) := by exact_mod_cast hlt
      have hltM : -p.eval ((y : ℕ) : ℤ) < ((m : ℕ) : ℤ) := lt_of_le_of_lt hleZ hltZ
      linarith
    let c : Polynomial ℤ → ℕ+ := fun p ↦
      if hp : p ∈ P then
        ⟨(((m : ℕ) : ℤ) + p.eval ((y : ℕ) : ℤ)).toNat, by
          have hp0 := hm_pos p hp
          omega⟩
      else 1
    have hc_val : ∀ p ∈ P, ((c p : ℕ) : ℤ) = ((m : ℕ) : ℤ) + p.eval ((y : ℕ) : ℤ) := by
      intro p hp
      have hp0 := hm_pos p hp
      simp only [c, hp, ↓reduceDIte]
      change (((((m : ℕ) : ℤ) + p.eval ((y : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
        ((m : ℕ) : ℤ) + p.eval ((y : ℕ) : ℤ)
      omega
    let F' : Finset ℕ+ :=
      F.image (· + m) ∪ (F ×ˢ P).image fun tp ↦ tp.1 + c tp.2
    obtain ⟨s', hs'⟩ := Set.isAddThickSet_iff.mp hB_thick F'
    refine ⟨m + s', fun t htF ↦ ?_⟩
    have htsB : t + (m + s') ∈ B := by
      have hm1 : t + m ∈ F' :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, htF, rfl⟩)
      have h1 := hs' (t + m) hm1
      rwa [add_assoc] at h1
    refine ⟨htsB, fun p hpP ↦ ?_⟩
    have hm2 : t + c p ∈ F' :=
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(t, p), Finset.mem_product.mpr ⟨htF, hpP⟩, rfl⟩)
    refine mem_intPolyShiftPreimage_iff.mpr ⟨(t + c p) + s', hs' (t + c p) hm2, ?_⟩
    have hcp := hc_val p hpP
    simp only [PNat.add_coe, Nat.cast_add]
    linarith
  have hA_ps : A.IsAddPiecewiseSyndeticSet := hA_thick.isAddPiecewiseSyndeticSet
  have hyA_ps : (y • A).IsAddPiecewiseSyndeticSet := IsAddPiecewiseSyndeticSet.smul_pnat hA_ps y
  have hyA_cov : y • A ⊆ R ∪ B := fun z _ ↦ hcov.symm ▸ Set.mem_univ z
  have hyAB_ps : ((y • A) ∩ B).IsAddPiecewiseSyndeticSet := by
    rcases IsAddPiecewiseSyndeticSet.union_or hyA_ps hyA_cov with hyAR | hyAB
    · exact False.elim (hR (hyAR.mono Set.inter_subset_right))
    · exact hyAB
  have hyAB_sub : (y • A) ∩ B ⊆ y • (Set.univ : Set ℕ+) := by
    rintro z ⟨⟨a, _, rfl⟩, _⟩
    exact ⟨a, Set.mem_univ a, rfl⟩
  have hquot_ps : (rightQuotientSet ((y • A) ∩ B) {y}).IsAddPiecewiseSyndeticSet :=
    IsAddPiecewiseSyndeticSet.rightQuotientSet_singleton_of_subset_smul hyAB_ps hyAB_sub
  have hquot_ne : (rightQuotientSet ((y • A) ∩ B) {y}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hquot_ps)
  obtain ⟨x, hx⟩ := hquot_ne
  rw [rightQuotientSet_singleton, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨⟨a, haA, hya⟩, hxyB⟩
  have hax : a = x := by
    apply PNat.eq
    apply Nat.eq_of_mul_eq_mul_left y.pos
    have h1 : ((y • a : ℕ+) : ℕ) = ((x * y : ℕ+) : ℕ) := congrArg PNat.val hya
    change (y : ℕ) * (a : ℕ) = (x : ℕ) * (y : ℕ) at h1
    linarith
  subst hax
  rcases haA with ⟨haB, haP⟩
  exact ⟨a, y, containsFullIntPolyPattern_iff.mpr ⟨haB, hyB, hxyB, haP⟩⟩

/-- In a binary cover `R ∪ B = Set.univ` of `ℕ+`, if one color is not additively piecewise
syndetic, then for any finite zero-constant integer polynomial family `P` there exist `x, y : ℕ+`
with `{x, y, x * y, x + p(y) : p ∈ P}` monochromatic in the other color. -/
theorem claim_c1 {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    {P : Finset (Polynomial ℤ)} (hP : IsZeroConstIntPoly P) :
    (¬ R.IsAddPiecewiseSyndeticSet → ∃ x y : ℕ+, ContainsFullIntPolyPattern P B x y) ∧
    (¬ B.IsAddPiecewiseSyndeticSet → ∃ x y : ℕ+, ContainsFullIntPolyPattern P R x y) :=
  ⟨fun hR ↦ claim_c1_aux hcov hR hP, fun hB ↦ claim_c1_aux (Set.union_comm R B ▸ hcov) hB hP⟩

/-- If both `R` and `B` are additively piecewise syndetic in `ℕ+`, then for every finite
zero-constant rational polynomial family `P` there exist `a₀ ∈ R`, `a₁ ∈ B`, and a common step
size `d : ℕ+` such that `a₀ + p(d) ∈ R` and `a₁ + p(d) ∈ B` for all `p ∈ P`. -/
theorem claim_common_step_size {R B : Set ℕ+}
    (hR : R.IsAddPiecewiseSyndeticSet) (hB : B.IsAddPiecewiseSyndeticSet)
    {P : Finset (Polynomial ℚ)} (hP : IsZeroConstRatPoly P) :
    ∃ a₀ ∈ R, ∃ a₁ ∈ B, ∃ d : ℕ+,
      (∀ p ∈ P, a₀ ∈ Set.ratPolyShiftPreimage p d R) ∧
      (∀ p ∈ P, a₁ ∈ Set.ratPolyShiftPreimage p d B) := by
  obtain ⟨_, hnR⟩ := exists_isIPrStar_ratPoly_vdw hR hP
  obtain ⟨_, hnB⟩ := exists_isIPrStar_ratPoly_vdw hB hP
  obtain ⟨d, hdR, hdB⟩ := (hnR.isIPStar.inter hnB.isIPStar).nonempty
  simp only [Set.mem_ofPred_eq] at hdR hdB
  have hR_ne : (R ∩ ⋂ p ∈ P, Set.ratPolyShiftPreimage p d R).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hdR)
  have hB_ne : (B ∩ ⋂ p ∈ P, Set.ratPolyShiftPreimage p d B).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hdB)
  obtain ⟨a₀, ha₀R, ha₀P⟩ := hR_ne
  obtain ⟨a₁, ha₁B, ha₁P⟩ := hB_ne
  rw [Set.mem_iInter₂] at ha₀P ha₁P
  exact ⟨a₀, ha₀R, a₁, ha₁B, d, ha₀P, ha₁P⟩

/-! ### Literal Claim 3.5 Counterexample -/

/-- Finite monomial family `{ (a / b) * X ^ j | 1 ≤ a, b ≤ 2 * k + 1, 1 ≤ j ≤ K }`. -/
noncomputable def monoPolyFinset (k K : ℕ) : Finset (Polynomial ℚ) :=
  ((Finset.Icc 1 (2 * k + 1) ×ˢ Finset.Icc 1 (2 * k + 1)) ×ˢ Finset.Icc 1 K).image
    fun ((a, b), j) ↦ Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j

/-- Definitional equation for `monoPolyFinset`. -/
theorem monoPolyFinset_def (k K : ℕ) :
    monoPolyFinset k K =
      ((Finset.Icc 1 (2 * k + 1) ×ˢ Finset.Icc 1 (2 * k + 1)) ×ˢ Finset.Icc 1 K).image
        fun ((a, b), j) ↦ Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j :=
  id rfl

/-- Membership characterization for `monoPolyFinset`. -/
@[simp, grind =]
theorem mem_monoPolyFinset_iff {k K : ℕ} {p : Polynomial ℚ} :
    p ∈ monoPolyFinset k K ↔
      ∃ a b j : ℕ, 1 ≤ a ∧ a ≤ 2 * k + 1 ∧ 1 ≤ b ∧ b ≤ 2 * k + 1 ∧ 1 ≤ j ∧ j ≤ K ∧
        Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j = p := by
  classical
  simp only [monoPolyFinset_def, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨a, b, j, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨hj1, hj2⟩⟩, rfl⟩
    exact ⟨a, b, j, ha1, ha2, hb1, hb2, hj1, hj2, rfl⟩
  · rintro ⟨a, b, j, ha1, ha2, hb1, hb2, hj1, hj2, rfl⟩
    exact ⟨a, b, j, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨hj1, hj2⟩⟩, rfl⟩

/-- Every polynomial in `monoPolyFinset k K` has zero constant term. -/
theorem isZeroConstRatPoly_monoPolyFinset (k K : ℕ) :
    IsZeroConstRatPoly (monoPolyFinset k K) := by
  refine isZeroConstRatPoly_iff.mpr fun p hp ↦ ?_
  obtain ⟨_, _, j, -, -, -, -, hj1, -, rfl⟩ := mem_monoPolyFinset_iff.mp hp
  have hj0 : j ≠ 0 := by omega
  simp [hj0]

attribute [irreducible] monoPolyFinset

/-- Alternating polynomial divisibility and evaluation condition: there exist `p, q ∈ P` with
`p ∣ q`, `q / p, p * q, (i : ℚ) • p, (i : ℚ) • q ∈ P` for `1 ≤ i ≤ k`, and alternating
evaluations at `d` in `R` and `B`. -/
def ClaimC2Condition (R B : Set ℕ+) (P : Finset (Polynomial ℚ)) (d : ℕ+) (k : ℕ) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ∣ q ∧ q / p ∈ P ∧ p * q ∈ P ∧
    (∀ i : ℕ+, (i : ℕ) ≤ k → ((i : ℕ) : ℚ) • p ∈ P ∧ ((i : ℕ) : ℚ) • q ∈ P) ∧
    (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
      (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
      (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
     ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
      (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
      (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))))

/-- Definitional equation for `ClaimC2Condition`. -/
theorem claimC2Condition_def (R B : Set ℕ+) (P : Finset (Polynomial ℚ)) (d : ℕ+) (k : ℕ) :
    ClaimC2Condition R B P d k =
      (∃ p ∈ P, ∃ q ∈ P, p ∣ q ∧ q / p ∈ P ∧ p * q ∈ P ∧
        (∀ i : ℕ+, (i : ℕ) ≤ k → ((i : ℕ) : ℚ) • p ∈ P ∧ ((i : ℕ) : ℚ) • q ∈ P) ∧
        (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
         ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))))) :=
  id rfl

/-- Unfolding equivalence for `ClaimC2Condition`. -/
@[simp, grind =]
theorem claimC2Condition_iff {R B : Set ℕ+} {P : Finset (Polynomial ℚ)} {d : ℕ+} {k : ℕ} :
    ClaimC2Condition R B P d k ↔
      ∃ p ∈ P, ∃ q ∈ P, p ∣ q ∧ q / p ∈ P ∧ p * q ∈ P ∧
        (∀ i : ℕ+, (i : ℕ) ≤ k → ((i : ℕ) : ℚ) • p ∈ P ∧ ((i : ℕ) : ℚ) • q ∈ P) ∧
        (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
         ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ)))) :=
  Iff.rfl

/-- Monochromatic power-product grid `{i * e, i * e^2 : 1 ≤ i ≤ 2 * k + 1} ⊆ S`. -/
def HasMonoPowerProdPair (k : ℕ) (S : Set ℕ+) (e : ℕ+) : Prop :=
  ∀ i : ℕ+, (i : ℕ) ≤ 2 * k + 1 → i * e ∈ S ∧ i * e ^ 2 ∈ S

/-- Definitional equation for `HasMonoPowerProdPair`. -/
theorem hasMonoPowerProdPair_def (k : ℕ) (S : Set ℕ+) (e : ℕ+) :
    HasMonoPowerProdPair k S e =
      (∀ i : ℕ+, (i : ℕ) ≤ 2 * k + 1 → i * e ∈ S ∧ i * e ^ 2 ∈ S) :=
  id rfl

/-- Unfolding equivalence for `HasMonoPowerProdPair`. -/
@[simp, grind =]
theorem hasMonoPowerProdPair_iff {k : ℕ} {S : Set ℕ+} {e : ℕ+} :
    HasMonoPowerProdPair k S e ↔
      ∀ i : ℕ+, (i : ℕ) ≤ 2 * k + 1 → i * e ∈ S ∧ i * e ^ 2 ∈ S :=
  Iff.rfl

private def inGrid9 (num den : ℕ) : Bool :=
  (List.range 9).any fun a0 ↦
    (List.range 9).any fun b0 ↦
      num * (b0 + 1) == (a0 + 1) * den

private def isGood9 (num den : ℕ) : Bool :=
  inGrid9 num den && (List.range 4).all fun i0 ↦ inGrid9 ((i0 + 1) * num) den

private lemma inGrid9_iff_exists {num den : ℕ} (hden : 0 < den) :
    inGrid9 num den = true ↔
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧
        (num : ℚ) / (den : ℚ) = (a : ℚ) / (b : ℚ) := by
  simp only [inGrid9, List.any_eq_true, List.mem_range, beq_iff_eq]
  have hdenQ : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  constructor
  · rintro ⟨a0, _, b0, _, heq⟩
    refine ⟨a0 + 1, b0 + 1, by omega, by omega, by omega, by omega, ?_⟩
    have hbQ : ((b0 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hdenQ hbQ]
    exact_mod_cast heq
  · rintro ⟨a, b, ha1, ha9, hb1, hb9, heq⟩
    refine ⟨a - 1, by omega, b - 1, by omega, ?_⟩
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (num : ℚ) * (b : ℚ) = (a : ℚ) * (den : ℚ) :=
      (div_eq_div_iff hdenQ hbQ).mp heq
    have hnat : num * b = a * den := by exact_mod_cast hmul
    have ha' : a - 1 + 1 = a := by omega
    have hb' : b - 1 + 1 = b := by omega
    rw [ha', hb']
    exact hnat

private lemma isGood9_iff {num den : ℕ} :
    isGood9 num den = true ↔
      inGrid9 num den = true ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 4 → inGrid9 (i * num) den = true := by
  simp only [isGood9, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi1 hi4
    have h1 := h (i - 1) (by omega)
    have hi' : i - 1 + 1 = i := by omega
    rwa [hi'] at h1
  · intro h i0 hi0
    exact h (i0 + 1) (by omega) (by omega)

private lemma isGood9_exists_mul_bad :
    ∀ a0 ∈ List.range 9, ∀ b0 ∈ List.range 9,
      isGood9 (a0 + 1) (b0 + 1) = true →
        ∃ i0 ∈ List.range 9,
          inGrid9 ((i0 + 1) * (a0 + 1)) (b0 + 1) = true ∧
          isGood9 ((i0 + 1) * (a0 + 1)) (b0 + 1) = false := by
  decide

private lemma two_mul_dvd_fact9 :
    ∀ b0 ∈ List.range 9, 2 * (b0 + 1) ∣ 362880 := by
  decide

private def inGrid9Prop (α : ℚ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 9 ∧ α = (a : ℚ) / (b : ℚ)

private def isGood9Prop (α : ℚ) : Prop :=
  inGrid9Prop α ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 4 → inGrid9Prop ((i : ℚ) * α)

private def badRatProp (α : ℚ) : Prop :=
  inGrid9Prop α ∧ ¬ isGood9Prop α

private lemma isGood9_iff_prop {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    isGood9 a b = true ↔ isGood9Prop ((a : ℚ) / (b : ℚ)) := by
  rw [isGood9_iff, isGood9Prop, inGrid9_iff_exists (by omega)]
  refine ⟨fun ⟨_, hall⟩ ↦ ⟨⟨a, b, ha1, ha9, hb1, hb9, rfl⟩, fun i hi1 hi4 ↦ ?_⟩,
    fun ⟨_, hall⟩ ↦ ⟨⟨a, b, ha1, ha9, hb1, hb9, rfl⟩, fun i hi1 hi4 ↦ ?_⟩⟩
  · have hi := (inGrid9_iff_exists (by omega)).mp (hall i hi1 hi4)
    rcases hi with ⟨a', b', ha'1, ha'9, hb'1, hb'9, heq⟩
    refine ⟨a', b', ha'1, ha'9, hb'1, hb'9, ?_⟩
    simpa [mul_div_assoc] using heq
  · rw [inGrid9_iff_exists (by omega)]
    obtain ⟨a', b', ha'1, ha'9, hb'1, hb'9, heq⟩ := hall i hi1 hi4
    refine ⟨a', b', ha'1, ha'9, hb'1, hb'9, ?_⟩
    simpa [mul_div_assoc] using heq

private lemma exists_mul_bad_of_good9Prop {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) (hg : isGood9Prop ((a : ℚ) / (b : ℚ))) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 9 ∧ badRatProp ((i : ℚ) * ((a : ℚ) / (b : ℚ))) := by
  have ha' : a - 1 + 1 = a := by omega
  have hb' : b - 1 + 1 = b := by omega
  have hg_bool : isGood9 a b = true := (isGood9_iff_prop ha1 ha9 hb1 hb9).mpr hg
  have hex := isGood9_exists_mul_bad (a - 1) (List.mem_range.mpr (by omega))
    (b - 1) (List.mem_range.mpr (by omega)) (by rw [ha', hb']; exact hg_bool)
  obtain ⟨i0, hi0, hing, hbad⟩ := hex
  have hi0_lt : i0 < 9 := List.mem_range.mp hi0
  rw [ha', hb'] at hing hbad
  rw [inGrid9_iff_exists (by omega)] at hing
  obtain ⟨a', b', ha'1, ha'9, hb'1, hb'9, hdiv_eq⟩ := hing
  have hmul_eq : ((i0 + 1 : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ)) = (a' : ℚ) / (b' : ℚ) := by
    simpa [mul_div_assoc] using hdiv_eq
  have hbad_prop : ¬ isGood9Prop ((a' : ℚ) / (b' : ℚ)) := by
    intro hg'
    have hg'_bool : isGood9 a' b' = true := (isGood9_iff_prop ha'1 ha'9 hb'1 hb'9).mpr hg'
    have hin : ∀ j : ℕ, 1 ≤ j →
        inGrid9 (j * ((i0 + 1) * a)) b = inGrid9 (j * a') b' := by
      intro j _
      apply Bool.eq_iff_iff.mpr
      rw [inGrid9_iff_exists (by omega), inGrid9_iff_exists (by omega)]
      have hmul : ((j * ((i0 + 1) * a) : ℕ) : ℚ) / (b : ℚ) =
          ((j * a' : ℕ) : ℚ) / (b' : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_mul, mul_div_assoc, mul_div_assoc, hmul_eq,
          ← mul_div_assoc, ← Nat.cast_mul]
      rw [hmul]
    have h0 : inGrid9 ((i0 + 1) * a) b = inGrid9 a' b' := by simpa using hin 1 le_rfl
    have heq_g : isGood9 ((i0 + 1) * a) b = isGood9 a' b' := by
      apply Bool.eq_iff_iff.mpr
      rw [isGood9_iff, isGood9_iff, h0]
      refine and_congr_right fun _ ↦ ?_
      refine forall_congr' fun j ↦ forall_congr' fun hj1 ↦ forall_congr' fun _ ↦ ?_
      rw [hin j hj1]
    rw [hbad, hg'_bool] at heq_g
    exact Bool.noConfusion heq_g
  refine ⟨i0 + 1, by omega, by omega, ⟨a', b', ha'1, ha'9, hb'1, hb'9, hmul_eq⟩, ?_⟩
  rwa [hmul_eq]

private def fact9 : ℕ+ := ⟨362880, by norm_num⟩

private def counterM (K : ℕ) : ℕ :=
  100 * (9 * (fact9 : ℕ) ^ K) ^ 2

private def counterB (K : ℕ) : Set ℕ+ :=
  {n : ℕ+ | ∃ α : ℚ, badRatProp α ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      ((n : ℕ) : ℚ) = α * ((fact9 : ℕ) : ℚ) ^ j} ∪
    {n : ℕ+ | counterM K < (n : ℕ) ∧ Odd (n : ℕ)}

private def counterR (K : ℕ) : Set ℕ+ :=
  (counterB K)ᶜ

private lemma grid9_bounds {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    (1 : ℚ) / 9 ≤ (a : ℚ) / (b : ℚ) ∧ (a : ℚ) / (b : ℚ) ≤ 9 := by
  have ha1Q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
  have ha9Q : (a : ℚ) ≤ 9 := by exact_mod_cast ha9
  have hb1Q : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb1
  have hb9Q : (b : ℚ) ≤ 9 := by exact_mod_cast hb9
  refine ⟨?_, (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

private lemma fact9_sep {α β : ℚ} {j j' : ℕ} (hα1 : (1 : ℚ) / 9 ≤ α) (hα2 : α ≤ 81)
    (hβ1 : (1 : ℚ) / 9 ≤ β) (hβ2 : β ≤ 9)
    (heq : α * ((fact9 : ℕ) : ℚ) ^ j = β * ((fact9 : ℕ) : ℚ) ^ j') :
    j = j' ∧ α = β := by
  have hd : ((fact9 : ℕ) : ℚ) = 362880 := by norm_num [fact9]
  have hdpos : (0 : ℚ) < ((fact9 : ℕ) : ℚ) := by rw [hd]; norm_num
  have hjj' : j = j' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : ((fact9 : ℕ) : ℚ) ^ (j + 1) ≤ ((fact9 : ℕ) : ℚ) ^ j' :=
        pow_le_pow_right₀ (by rw [hd]; norm_num) hlt
      have hpos : (0 : ℚ) < ((fact9 : ℕ) : ℚ) ^ j := by positivity
      have h1 : α * ((fact9 : ℕ) : ℚ) ^ j ≤ 81 * ((fact9 : ℕ) : ℚ) ^ j :=
        mul_le_mul_of_nonneg_right hα2 hpos.le
      have h2 : 81 * ((fact9 : ℕ) : ℚ) ^ j <
          ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ (j + 1) := by
        rw [pow_succ', hd]
        rw [hd] at hpos
        linarith
      have h3 : ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ (j + 1) ≤
          β * ((fact9 : ℕ) : ℚ) ^ j' := by
        calc
          ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ (j + 1)
            ≤ ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ j' :=
              mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ ≤ β * ((fact9 : ℕ) : ℚ) ^ j' :=
              mul_le_mul_of_nonneg_right hβ1 (by positivity)
      linarith
    · have hpow : ((fact9 : ℕ) : ℚ) ^ (j' + 1) ≤ ((fact9 : ℕ) : ℚ) ^ j :=
        pow_le_pow_right₀ (by rw [hd]; norm_num) hgt
      have hpos : (0 : ℚ) < ((fact9 : ℕ) : ℚ) ^ j' := by positivity
      have h1 : β * ((fact9 : ℕ) : ℚ) ^ j' ≤ 9 * ((fact9 : ℕ) : ℚ) ^ j' :=
        mul_le_mul_of_nonneg_right hβ2 hpos.le
      have h2 : 9 * ((fact9 : ℕ) : ℚ) ^ j' <
          ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ (j' + 1) := by
        rw [pow_succ', hd]
        rw [hd] at hpos
        linarith
      have h3 : ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ (j' + 1) ≤
          α * ((fact9 : ℕ) : ℚ) ^ j := by
        calc
          ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ (j' + 1)
            ≤ ((1 : ℚ) / 9) * ((fact9 : ℕ) : ℚ) ^ j :=
              mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ ≤ α * ((fact9 : ℕ) : ℚ) ^ j :=
              mul_le_mul_of_nonneg_right hα1 (by positivity)
      linarith
  refine ⟨hjj', ?_⟩
  subst hjj'
  exact mul_right_cancel₀ (pow_ne_zero j hdpos.ne') heq

private lemma mono_eval_even_pos {a b j : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hj1 : 1 ≤ j) :
    ∃ m : ℕ, 1 ≤ m ∧
      ((a : ℚ) / (b : ℚ)) * ((fact9 : ℕ) : ℚ) ^ j = ((2 * m : ℕ) : ℚ) := by
  have hdvd : 2 * b ∣ 362880 := by
    have h := two_mul_dvd_fact9 (b - 1) (List.mem_range.mpr (by omega))
    rwa [show b - 1 + 1 = b by omega] at h
  rcases hdvd with ⟨q, hq⟩
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := by omega
    rw [hqz, mul_zero] at hq
    omega
  refine ⟨a * q * (fact9 : ℕ) ^ (j - 1), ?_, ?_⟩
  · have hpow1 : 1 ≤ (fact9 : ℕ) ^ (j - 1) := Nat.one_le_pow _ _ fact9.pos
    exact Nat.mul_pos (Nat.mul_pos ha1 hq1) hpow1
  · have hj_eq : j = (j - 1) + 1 := by omega
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfQ : ((fact9 : ℕ) : ℚ) = 2 * (b : ℚ) * (q : ℚ) := by
      change ((362880 : ℕ) : ℚ) = 2 * (b : ℚ) * (q : ℚ)
      exact_mod_cast hq
    calc
      ((a : ℚ) / (b : ℚ)) * ((fact9 : ℕ) : ℚ) ^ j
        = ((a : ℚ) / (b : ℚ)) * (((fact9 : ℕ) : ℚ) ^ (j - 1) * ((fact9 : ℕ) : ℚ)) := by
            conv_lhs => rw [hj_eq, pow_succ]
      _ = ((a : ℚ) / (b : ℚ)) * (2 * (b : ℚ) * (q : ℚ)) * ((fact9 : ℕ) : ℚ) ^ (j - 1) := by
            conv_lhs => rhs; rhs; rw [hfQ]
            ring
      _ = ((2 * (a * q * (fact9 : ℕ) ^ (j - 1)) : ℕ) : ℚ) := by
            push_cast; field_simp

private lemma counterM_even (K : ℕ) : Even (counterM K) := by
  refine ⟨50 * (9 * (fact9 : ℕ) ^ K) ^ 2, ?_⟩
  dsimp only [counterM]
  ring

private lemma le_counterM_of_mul {K i a b j : ℕ} (hi : i ≤ 9) (ha : a ≤ 9)
    (hb : 1 ≤ b) (hj : j ≤ K) {n : ℕ+}
    (hn : ((n : ℕ) : ℚ) = ((i : ℚ) * ((a : ℚ) / (b : ℚ))) * ((fact9 : ℕ) : ℚ) ^ j) :
    (n : ℕ) ≤ counterM K := by
  have hpow : ((fact9 : ℕ) : ℚ) ^ j ≤ ((fact9 : ℕ) : ℚ) ^ K :=
    pow_le_pow_right₀ (by norm_num [fact9]) hj
  have hbd : ((n : ℕ) : ℚ) ≤ (counterM K : ℚ) := by
    rw [hn]
    have h1 : (i : ℚ) * ((a : ℚ) / (b : ℚ)) ≤ 81 := by
      have hiQ : (i : ℚ) ≤ 9 := by exact_mod_cast hi
      have haQ : (a : ℚ) ≤ 9 := by exact_mod_cast ha
      have hbQ : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
      have hdiv : (a : ℚ) / (b : ℚ) ≤ 9 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      nlinarith
    have h2 : 81 * ((fact9 : ℕ) : ℚ) ^ K ≤ (counterM K : ℚ) := by
      dsimp only [counterM]
      push_cast
      nlinarith [show (1 : ℚ) ≤ ((fact9 : ℕ) : ℚ) ^ K from
        one_le_pow₀ (by norm_num [fact9])]
    calc
      ((i : ℚ) * ((a : ℚ) / (b : ℚ))) * ((fact9 : ℕ) : ℚ) ^ j
        ≤ 81 * ((fact9 : ℕ) : ℚ) ^ j := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 81 * ((fact9 : ℕ) : ℚ) ^ K := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ (counterM K : ℚ) := h2
  exact_mod_cast hbd

private lemma counterB_not_mem_of_even_gt {K : ℕ} {n : ℕ+}
    (hgt : counterM K < (n : ℕ)) (hev : Even (n : ℕ)) : n ∉ counterB K := by
  rintro (⟨α, ⟨⟨a, b, _, ha9, hb1, _, rfl⟩, -⟩, j, -, hjK, heq⟩ | ⟨_, hod⟩)
  · have hle := le_counterM_of_mul (i := 1) (by norm_num) ha9 hb1 hjK (by simpa using heq)
    omega
  · exact (Nat.not_odd_iff_even.mpr hev) hod

private lemma counterB_mem_of_odd_gt {K : ℕ} {n : ℕ+}
    (hgt : counterM K < (n : ℕ)) (hod : Odd (n : ℕ)) : n ∈ counterB K :=
  Or.inr ⟨hgt, hod⟩

private lemma counterR_syndetic (K : ℕ) : (counterR K).IsAddSyndeticSet := by
  rw [Set.isAddSyndeticSet_iff]
  let t₁ : ℕ+ := ⟨2 * counterM K + 2, by omega⟩
  let t₂ : ℕ+ := ⟨2 * counterM K + 3, by omega⟩
  refine ⟨{t₁, t₂}, fun s ↦ ?_⟩
  rcases Nat.even_or_odd (2 * counterM K + 2 + (s : ℕ)) with hev | hod
  · refine ⟨t₁, Finset.mem_insert_self _ _, counterB_not_mem_of_even_gt ?_ hev⟩
    change counterM K < 2 * counterM K + 2 + (s : ℕ)
    omega
  · refine ⟨t₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      counterB_not_mem_of_even_gt ?_ ?_⟩
    · change counterM K < 2 * counterM K + 3 + (s : ℕ)
      omega
    · rcases hod with ⟨r, hr⟩
      refine ⟨r + 1, ?_⟩
      change 2 * counterM K + 3 + (s : ℕ) = (r + 1) + (r + 1)
      omega

private lemma counterB_syndetic (K : ℕ) : (counterB K).IsAddSyndeticSet := by
  rw [Set.isAddSyndeticSet_iff]
  let t₁ : ℕ+ := ⟨2 * counterM K + 2, by omega⟩
  let t₂ : ℕ+ := ⟨2 * counterM K + 3, by omega⟩
  refine ⟨{t₁, t₂}, fun s ↦ ?_⟩
  rcases Nat.even_or_odd (2 * counterM K + 2 + (s : ℕ)) with hev | hod
  · refine ⟨t₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      counterB_mem_of_odd_gt ?_ ?_⟩
    · change counterM K < 2 * counterM K + 3 + (s : ℕ)
      omega
    · rcases hev with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      change 2 * counterM K + 3 + (s : ℕ) = 2 * r + 1
      omega
  · exact ⟨t₁, Finset.mem_insert_self _ _,
      counterB_mem_of_odd_gt (by change counterM K < 2 * counterM K + 2 + (s : ℕ); omega) hod⟩

private lemma coeff_smul_mono_eq {i : ℕ+} {p : Polynomial ℚ} {a b j a' b' j' : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hp : Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j = p)
    (hsmul : ((i : ℕ) : ℚ) • p =
      Polynomial.C ((a' : ℚ) / (b' : ℚ)) * Polynomial.X ^ j') :
    j' = j ∧ ((i : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ)) = (a' : ℚ) / (b' : ℚ) := by
  rw [← hp, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul] at hsmul
  have hcoeff := congrArg (fun q : Polynomial ℚ ↦ q.coeff j) hsmul
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff
  have hne : ((i : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ)) ≠ 0 := by
    have hi0 : (0 : ℚ) < ((i : ℕ) : ℚ) := by exact_mod_cast i.pos
    have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha1
    have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
    positivity
  split_ifs at hcoeff with hjj
  · exact ⟨hjj.symm, hcoeff⟩
  · exact False.elim (hne hcoeff)

private lemma counterB_not_mem_of_good {K a b j : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) (hjK : j ≤ K)
    (hgood : isGood9Prop ((a : ℚ) / (b : ℚ)))
    {v : ℕ+} (hvB : v ∈ counterB K)
    (hveq : ((v : ℕ) : ℚ) = ((a : ℚ) / (b : ℚ)) * ((fact9 : ℕ) : ℚ) ^ j) : False := by
  rcases hvB with ⟨α, ⟨⟨a', b', ha'1, ha'9, hb'1, hb'9, rfl⟩, hbad⟩, j', -, -, hveq'⟩ |
      ⟨hgt, -⟩
  · have hα := grid9_bounds ha1 ha9 hb1 hb9
    have hβ := grid9_bounds ha'1 ha'9 hb'1 hb'9
    obtain ⟨-, hrat_eq⟩ :=
      fact9_sep hα.1 (by linarith) hβ.1 hβ.2 (hveq.symm.trans hveq')
    rw [hrat_eq] at hgood
    exact hbad hgood
  · have hle := le_counterM_of_mul (i := 1) (by norm_num) ha9 hb1 hjK (by simpa using hveq)
    exact absurd hgt (not_lt.mpr hle)

private lemma not_claimC2Condition_counter (K : ℕ) :
    ¬ ClaimC2Condition (counterR K) (counterB K) (monoPolyFinset 4 K) fact9 4 := by
  intro hc2
  obtain ⟨p, hpP, q, hqP, -, -, -, hscal, hcol⟩ := claimC2Condition_iff.mp hc2
  have no_B_of_mem : ∀ s ∈ monoPolyFinset 4 K,
      (∀ i : ℕ+, (i : ℕ) ≤ 4 → ((i : ℕ) : ℚ) • s ∈ monoPolyFinset 4 K) →
      ∀ v ∈ counterB K, ((v : ℕ) : ℚ) ≠ s.eval ((fact9 : ℕ) : ℚ) := by
    intro s hsP hscal_s v hvB hveq
    obtain ⟨a, b, j, ha1, ha9, hb1, hb9, -, hjK, hs_eq⟩ := mem_monoPolyFinset_iff.mp hsP
    have hgood : isGood9Prop ((a : ℚ) / (b : ℚ)) := by
      refine ⟨⟨a, b, ha1, ha9, hb1, hb9, rfl⟩, fun i hi1 hi4 ↦ ?_⟩
      let ip : ℕ+ := ⟨i, by omega⟩
      obtain ⟨a', b', _, ha'1, ha'9, hb'1, hb'9, -, -, his_eq⟩ :=
        mem_monoPolyFinset_iff.mp (hscal_s ip hi4)
      obtain ⟨-, heq'⟩ := coeff_smul_mono_eq ha1 hb1 hs_eq his_eq.symm
      exact ⟨a', b', ha'1, ha'9, hb'1, hb'9, by simpa [ip] using heq'⟩
    have hseval : s.eval ((fact9 : ℕ) : ℚ) = ((a : ℚ) / (b : ℚ)) * ((fact9 : ℕ) : ℚ) ^ j := by
      rw [← hs_eq]; simp
    exact counterB_not_mem_of_good ha1 ha9 hb1 hb9 hjK hgood hvB (hveq.trans hseval)
  rcases hcol with ⟨-, ⟨qv, hqvB, hqveq⟩, -⟩ | ⟨⟨pv, hpvB, hpveq⟩, -⟩
  · exact no_B_of_mem q hqP (fun i hi ↦ (hscal i hi).2) qv hqvB hqveq
  · exact no_B_of_mem p hpP (fun i hi ↦ (hscal i hi).1) pv hpvB hpveq

private lemma not_hasMonoPowerProdPair_counter (K : ℕ) {e : ℕ+}
    (hp : ∃ p ∈ monoPolyFinset 4 K, ((e : ℕ) : ℚ) = p.eval ((fact9 : ℕ) : ℚ)) :
    ¬ (HasMonoPowerProdPair 4 (counterR K) e ∨ HasMonoPowerProdPair 4 (counterB K) e) := by
  rintro hmono
  rcases hp with ⟨p, hpP, he_eq⟩
  obtain ⟨a, b, j, ha1, ha9, hb1, hb9, hj1, hjK, hp_eq⟩ := mem_monoPolyFinset_iff.mp hpP
  have he_rat : ((e : ℕ) : ℚ) = ((a : ℚ) / (b : ℚ)) * ((fact9 : ℕ) : ℚ) ^ j := by
    rw [he_eq, ← hp_eq]; simp
  by_cases hgood : isGood9Prop ((a : ℚ) / (b : ℚ))
  · rcases hmono with hR | hB
    · obtain ⟨i, hi1, hi9, hbad_mul⟩ := exists_mul_bad_of_good9Prop ha1 ha9 hb1 hb9 hgood
      let ip : ℕ+ := ⟨i, by omega⟩
      have hieR : ip * e ∈ counterR K := (hR ip (by change i ≤ 9; omega)).1
      have hieB : ip * e ∈ counterB K := by
        refine Or.inl ⟨(ip : ℚ) * ((a : ℚ) / (b : ℚ)), ?_, j, hj1, hjK, ?_⟩
        · simpa [ip] using hbad_mul
        · rw [PNat.mul_coe, Nat.cast_mul, he_rat, mul_assoc]
      exact hieR hieB
    · have heB : e ∈ counterB K := by simpa using (hB 1 (by norm_num)).1
      exact counterB_not_mem_of_good ha1 ha9 hb1 hb9 hjK hgood heB he_rat
  · have hbad : badRatProp ((a : ℚ) / (b : ℚ)) := ⟨⟨a, b, ha1, ha9, hb1, hb9, rfl⟩, hgood⟩
    rcases hmono with hR | hB
    · have heR : e ∈ counterR K := by simpa using (hR 1 (by norm_num)).1
      exact heR (Or.inl ⟨(a : ℚ) / (b : ℚ), hbad, j, hj1, hjK, he_rat⟩)
    · have hnot_all : ¬ (∀ i : ℕ, 1 ≤ i → i ≤ 4 → inGrid9Prop ((i : ℚ) * ((a : ℚ) / (b : ℚ)))) :=
        fun hall ↦ hgood ⟨⟨a, b, ha1, ha9, hb1, hb9, rfl⟩, hall⟩
      push Not at hnot_all
      obtain ⟨i, hi1, hi4, hnot_grid⟩ := hnot_all
      let ip : ℕ+ := ⟨i, by omega⟩
      have hieB : ip * e ∈ counterB K := (hB ip (by change i ≤ 9; omega)).1
      have hie_val : ((ip * e : ℕ+) : ℚ) =
          (((ip : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ))) * ((fact9 : ℕ) : ℚ) ^ j := by
        rw [PNat.mul_coe, Nat.cast_mul, he_rat, mul_assoc]
      rcases hieB with ⟨α, ⟨⟨a', b', ha'1, ha'9, hb'1, hb'9, rfl⟩, -⟩, j', -, -, heq'⟩ |
          ⟨hgt, -⟩
      · have hα := grid9_bounds ha1 ha9 hb1 hb9
        have hia1 : (1 : ℚ) / 9 ≤ ((ip : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ)) := by
          have : (1 : ℚ) ≤ ((ip : ℕ) : ℚ) := by exact_mod_cast ip.pos
          nlinarith [hα.1]
        have hia81 : ((ip : ℕ) : ℚ) * ((a : ℚ) / (b : ℚ)) ≤ 81 := by
          have : ((ip : ℕ) : ℚ) ≤ 9 := by exact_mod_cast (by change i ≤ 9; omega)
          nlinarith [hα.2]
        have hβ := grid9_bounds ha'1 ha'9 hb'1 hb'9
        obtain ⟨-, hrat_eq⟩ := fact9_sep hia1 hia81 hβ.1 hβ.2 (hie_val.symm.trans heq')
        exact hnot_grid ⟨a', b', ha'1, ha'9, hb'1, hb'9, by simpa [ip] using hrat_eq⟩
      · have hle := le_counterM_of_mul (i := i) (by omega) ha9 hb1 hjK
          (by simpa [ip] using hie_val)
        exact absurd hgt (not_lt.mpr hle)

/-- Disproof of the literal polynomial-distribution monomial claim: for `k = 4` and every `K ≥ 1`,
there exist a disjoint two-coloring `R, B` of `ℕ+` (both additively piecewise syndetic), `a₀ ∈ R`,
`a₁ ∈ B`, and `d : ℕ+` with `a₀ + P(d) ⊆ R` and `a₁ + P(d) ⊆ B` for `P = monoPolyFinset 4 K`,
such that `ClaimC2Condition R B P d 4` fails and no `e ∈ P(d)` satisfies
`HasMonoPowerProdPair 4 R e` or `HasMonoPowerProdPair 4 B e`. -/
theorem not_claim_c3_literal :
    ∀ K : ℕ, 1 ≤ K →
      ∃ (R B : Set ℕ+) (a₀ a₁ d : ℕ+),
        R ∪ B = Set.univ ∧ Disjoint R B ∧
        R.IsAddPiecewiseSyndeticSet ∧ B.IsAddPiecewiseSyndeticSet ∧
        a₀ ∈ R ∧ a₁ ∈ B ∧
        (∀ p ∈ monoPolyFinset 4 K,
          a₀ ∈ Set.ratPolyShiftPreimage p d R ∧
          a₁ ∈ Set.ratPolyShiftPreimage p d B) ∧
        ¬ ClaimC2Condition R B (monoPolyFinset 4 K) d 4 ∧
        ∀ e : ℕ+, (∃ p ∈ monoPolyFinset 4 K, ((e : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) →
          ¬ (HasMonoPowerProdPair 4 R e ∨ HasMonoPowerProdPair 4 B e) := by
  intro K _
  let a₀ : ℕ+ := ⟨counterM K + 2, Nat.succ_pos _⟩
  let a₁ : ℕ+ := ⟨counterM K + 1, Nat.succ_pos _⟩
  refine ⟨counterR K, counterB K, a₀, a₁, fact9,
    Set.compl_union_self _, disjoint_compl_left,
    (counterR_syndetic K).isAddPiecewiseSyndeticSet,
    (counterB_syndetic K).isAddPiecewiseSyndeticSet, ?_, ?_, ?_,
    not_claimC2Condition_counter K, fun e hp ↦ not_hasMonoPowerProdPair_counter K hp⟩
  · exact counterB_not_mem_of_even_gt (by change counterM K < counterM K + 2; omega)
      ((counterM_even K).add ⟨1, rfl⟩)
  · refine counterB_mem_of_odd_gt (by change counterM K < counterM K + 1; omega) ?_
    rcases counterM_even K with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    change counterM K + 1 = 2 * r + 1
    omega
  · intro p hp
    obtain ⟨a, b, j, ha1, _, hb1, hb9, hj1, _, rfl⟩ := mem_monoPolyFinset_iff.mp hp
    obtain ⟨m, hm1, hmeq⟩ := mono_eval_even_pos ha1 hb1 hb9 hj1
    let mp : ℕ+ := ⟨2 * m, by omega⟩
    have hpeval : (Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j).eval ((fact9 : ℕ) : ℚ) =
        ((mp : ℕ) : ℚ) := by simp [mp, hmeq]
    refine ⟨Set.mem_ratPolyShiftPreimage_iff.mpr ⟨a₀ + mp, ?_, by
        rw [hpeval]; simp [PNat.add_coe]⟩,
      Set.mem_ratPolyShiftPreimage_iff.mpr ⟨a₁ + mp, ?_, by
        rw [hpeval]; simp [PNat.add_coe]⟩⟩
    · exact counterB_not_mem_of_even_gt (by change counterM K < counterM K + 2 + 2 * m; omega)
        (((counterM_even K).add ⟨1, rfl⟩).add ⟨m, by ring⟩)
    · refine counterB_mem_of_odd_gt (by change counterM K < counterM K + 1 + 2 * m; omega) ?_
      rcases counterM_even K with ⟨r, hr⟩
      refine ⟨r + m, ?_⟩
      change counterM K + 1 + 2 * m = 2 * (r + m) + 1
      omega

/-! ### Sharp Repair of Claims 3.4 and 3.5, and First Proof of Theorem 1.2 -/

/-- Repaired Case-2/3 polynomial condition: extends `ClaimC2Condition` with an explicit quotient
`r` (`q = p * r`), scalar multiples of `r` and `p * q`, and binomials `C i * r + C j * p ∈ P`. -/
def ClaimC2RepairedCond (R B : Set ℕ+) (P : Finset (Polynomial ℚ)) (d : ℕ+) (k : ℕ) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
    q = p * r ∧ p * q ∈ P ∧
    (∀ i : ℕ+, (i : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * p ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * q ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * r ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * (p * q) ∈ P) ∧
    (∀ i j : ℕ+, (i : ℕ) ≤ k → (j : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * r + Polynomial.C ((j : ℕ) : ℚ) * p ∈ P) ∧
    (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
      (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
      (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
     ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
      (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
      (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))))

/-- Definitional equation for `ClaimC2RepairedCond`. -/
theorem claimC2RepairedCond_def (R B : Set ℕ+) (P : Finset (Polynomial ℚ)) (d : ℕ+) (k : ℕ) :
    ClaimC2RepairedCond R B P d k =
      (∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
        q = p * r ∧ p * q ∈ P ∧
        (∀ i : ℕ+, (i : ℕ) ≤ k →
          Polynomial.C ((i : ℕ) : ℚ) * p ∈ P ∧
          Polynomial.C ((i : ℕ) : ℚ) * q ∈ P ∧
          Polynomial.C ((i : ℕ) : ℚ) * r ∈ P ∧
          Polynomial.C ((i : ℕ) : ℚ) * (p * q) ∈ P) ∧
        (∀ i j : ℕ+, (i : ℕ) ≤ k → (j : ℕ) ≤ k →
          Polynomial.C ((i : ℕ) : ℚ) * r + Polynomial.C ((j : ℕ) : ℚ) * p ∈ P) ∧
        (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
         ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))))) :=
  id rfl

/-- Unfolding equivalence for `ClaimC2RepairedCond`. -/
@[simp, grind =]
theorem claimC2RepairedCond_iff {R B : Set ℕ+} {P : Finset (Polynomial ℚ)} {d : ℕ+} {k : ℕ} :
    ClaimC2RepairedCond R B P d k ↔
      ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
        q = p * r ∧ p * q ∈ P ∧
        (∀ i : ℕ+, (i : ℕ) ≤ k →
          Polynomial.C ((i : ℕ) : ℚ) * p ∈ P ∧
          Polynomial.C ((i : ℕ) : ℚ) * q ∈ P ∧
          Polynomial.C ((i : ℕ) : ℚ) * r ∈ P ∧
          Polynomial.C ((i : ℕ) : ℚ) * (p * q) ∈ P) ∧
        (∀ i j : ℕ+, (i : ℕ) ≤ k → (j : ℕ) ≤ k →
          Polynomial.C ((i : ℕ) : ℚ) * r + Polynomial.C ((j : ℕ) : ℚ) * p ∈ P) ∧
        (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
         ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
          (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
          (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ)))) :=
  Iff.rfl

private theorem claim_c2_repaired_aux {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    {P : Finset (Polynomial ℚ)} {a₀ d : ℕ+} {k : ℕ}
    (ha₀R : a₀ ∈ R) (ha₀ : ∀ s ∈ P, a₀ ∈ Set.ratPolyShiftPreimage s d R)
    {p q r : Polynomial ℚ} (hqr : q = p * r)
    (hscal : ∀ i : ℕ+, (i : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * p ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * q ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * r ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * (p * q) ∈ P)
    (hsum : ∀ i j : ℕ+, (i : ℕ) ≤ k → (j : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * r + Polynomial.C ((j : ℕ) : ℚ) * p ∈ P)
    {pv qv pqv : ℕ+} (hpvR : pv ∈ R) (hpv : ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ))
    (hqvB : qv ∈ B) (hqv : ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ))
    (hpqvR : pqv ∈ R) (hpqv : ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ)) :
    HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B := by
  by_cases hc0 : a₀ * pv ∈ R
  · refine Or.inl ((hasMonoSumProdProg_iff_pnat k R).mpr ⟨a₀, pv, ha₀R, hpvR, hc0, ?_⟩)
    intro i hi
    obtain ⟨z, hzR, hzeq⟩ := Set.mem_ratPolyShiftPreimage_iff.mp (ha₀ _ (hscal i hi).1)
    have hnat : ((z : ℕ) : ℚ) = ((a₀ + i * pv : ℕ+) : ℚ) := by
      rw [hzeq, Polynomial.eval_mul, Polynomial.eval_C, ← hpv]
      simp [PNat.add_coe, PNat.mul_coe]
    have hzeq' : a₀ + i * pv = z := PNat.eq (by exact_mod_cast hnat.symm)
    exact hzeq' ▸ hzR
  · by_cases hc1 : ∃ i : ℕ+, (i : ℕ) ≤ k ∧ a₀ * pv + i * qv ∈ R
    · obtain ⟨i, hi, hiR⟩ := hc1
      obtain ⟨x, hxR, hxeq⟩ := Set.mem_ratPolyShiftPreimage_iff.mp (ha₀ _ (hscal i hi).2.2.1)
      refine Or.inl ((hasMonoSumProdProg_iff_pnat k R).mpr ⟨x, pv, hxR, hpvR, ?_, ?_⟩)
      · have hmulQ : ((x * pv : ℕ+) : ℚ) = ((a₀ * pv + i * qv : ℕ+) : ℚ) := by
          simp only [PNat.mul_coe, PNat.add_coe, Nat.cast_mul, Nat.cast_add]
          rw [hxeq, Polynomial.eval_mul, Polynomial.eval_C, hpv, hqv, hqr, Polynomial.eval_mul]
          ring
        have hmul_eq : x * pv = a₀ * pv + i * qv := PNat.eq (by exact_mod_cast hmulQ)
        exact hmul_eq ▸ hiR
      · intro j hj
        obtain ⟨z, hzR, hzeq⟩ := Set.mem_ratPolyShiftPreimage_iff.mp (ha₀ _ (hsum i j hi hj))
        have haddQ : ((z : ℕ) : ℚ) = ((x + j * pv : ℕ+) : ℚ) := by
          simp only [PNat.add_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_mul]
          rw [hzeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_C, hpv, hxeq, Polynomial.eval_mul,
            Polynomial.eval_C]
          ring
        have hadd_eq : x + j * pv = z := PNat.eq (by exact_mod_cast haddQ.symm)
        exact hadd_eq ▸ hzR
    · by_cases hc2 : a₀ * pqv ∈ R
      · refine Or.inl ((hasMonoSumProdProg_iff_pnat k R).mpr ⟨a₀, pqv, ha₀R, hpqvR, hc2, ?_⟩)
        intro i hi
        obtain ⟨z, hzR, hzeq⟩ :=
          Set.mem_ratPolyShiftPreimage_iff.mp (ha₀ _ (hscal i hi).2.2.2)
        have hnat : ((z : ℕ) : ℚ) = ((a₀ + i * pqv : ℕ+) : ℚ) := by
          rw [hzeq, Polynomial.eval_mul, Polynomial.eval_C, ← hpqv]
          simp [PNat.add_coe, PNat.mul_coe]
        have hzeq' : a₀ + i * pqv = z := PNat.eq (by exact_mod_cast hnat.symm)
        exact hzeq' ▸ hzR
      · have h0B : a₀ * pv ∈ B := (hcov.symm ▸ Set.mem_univ (a₀ * pv)).resolve_left hc0
        have h2B : a₀ * pqv ∈ B := (hcov.symm ▸ Set.mem_univ (a₀ * pqv)).resolve_left hc2
        refine Or.inr ((hasMonoSumProdProg_iff_pnat k B).mpr ⟨a₀ * pv, qv, h0B, hqvB, ?_, ?_⟩)
        · have hmulQ : (((a₀ * pv) * qv : ℕ+) : ℚ) = ((a₀ * pqv : ℕ+) : ℚ) := by
            simp only [PNat.mul_coe, Nat.cast_mul]
            rw [hpv, hqv, hpqv, Polynomial.eval_mul]
            ring
          have hmul_eq : (a₀ * pv) * qv = a₀ * pqv := PNat.eq (by exact_mod_cast hmulQ)
          exact hmul_eq ▸ h2B
        · intro i hi
          have hnotR : a₀ * pv + i * qv ∉ R := fun hRmem ↦ hc1 ⟨i, hi, hRmem⟩
          exact (hcov.symm ▸ Set.mem_univ (a₀ * pv + i * qv)).resolve_left hnotR

/-- Polynomial distribution three-case lemma: if `R ∪ B = Set.univ`, `a₀ + P(d) ⊆ R`,
`a₁ + P(d) ⊆ B`, and `ClaimC2RepairedCond R B P d k` holds, then
`HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B`. -/
theorem claim_c2_repaired {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    {P : Finset (Polynomial ℚ)} {a₀ a₁ d : ℕ+} {k : ℕ}
    (ha₀R : a₀ ∈ R) (ha₁B : a₁ ∈ B)
    (ha₀ : ∀ s ∈ P, a₀ ∈ Set.ratPolyShiftPreimage s d R)
    (ha₁ : ∀ s ∈ P, a₁ ∈ Set.ratPolyShiftPreimage s d B)
    {p q r : Polynomial ℚ} :
    p ∈ P → q ∈ P → r ∈ P → q = p * r → p * q ∈ P →
    (∀ i : ℕ+, (i : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * p ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * q ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * r ∈ P ∧
      Polynomial.C ((i : ℕ) : ℚ) * (p * q) ∈ P) →
    (∀ i j : ℕ+, (i : ℕ) ≤ k → (j : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * r + Polynomial.C ((j : ℕ) : ℚ) * p ∈ P) →
    (((∃ pv ∈ R, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
        (∃ qv ∈ B, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
        (∃ pqv ∈ R, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ))) ∨
      ((∃ pv ∈ B, ((pv : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
        (∃ qv ∈ R, ((qv : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ)) ∧
        (∃ pqv ∈ B, ((pqv : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ)))) →
    HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B := by
  intro _ _ _ hqr _ hscal hsum hcol
  rcases hcol with
    ⟨⟨pv, hpvR, hpv⟩, ⟨qv, hqvB, hqv⟩, ⟨pqv, hpqvR, hpqv⟩⟩ |
    ⟨⟨pv, hpvB, hpv⟩, ⟨qv, hqvR, hqv⟩, ⟨pqv, hpqvB, hpqv⟩⟩
  · exact claim_c2_repaired_aux hcov ha₀R ha₀ hqr hscal hsum hpvR hpv hqvB hqv hpqvR hpqv
  · exact (claim_c2_repaired_aux (Set.union_comm R B ▸ hcov) ha₁B ha₁ hqr hscal hsum
      hpvB hpv hqvR hqv hpqvB hpqv).symm

/-- Extended monomial polynomial family with numerators up to `(k + 1) * (2 * k + 1)` and
denominators up to `2 * k + 1`. -/
noncomputable def extMonoPolyFinset (k K : ℕ) : Finset (Polynomial ℚ) :=
  ((Finset.Icc 1 ((k + 1) * (2 * k + 1)) ×ˢ Finset.Icc 1 (2 * k + 1)) ×ˢ Finset.Icc 1 K).image
    fun ((a, b), j) ↦ Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j

/-- Definitional equation for `extMonoPolyFinset`. -/
theorem extMonoPolyFinset_def (k K : ℕ) :
    extMonoPolyFinset k K =
      ((Finset.Icc 1 ((k + 1) * (2 * k + 1)) ×ˢ Finset.Icc 1 (2 * k + 1)) ×ˢ Finset.Icc 1 K).image
        fun ((a, b), j) ↦ Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j :=
  id rfl

/-- Membership characterization for `extMonoPolyFinset`. -/
@[simp, grind =]
theorem mem_extMonoPolyFinset_iff {k K : ℕ} {p : Polynomial ℚ} :
    p ∈ extMonoPolyFinset k K ↔
      ∃ a b j : ℕ, 1 ≤ a ∧ a ≤ (k + 1) * (2 * k + 1) ∧ 1 ≤ b ∧ b ≤ 2 * k + 1 ∧
        1 ≤ j ∧ j ≤ K ∧ Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ j = p := by
  classical
  simp only [extMonoPolyFinset_def, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨a, b, j, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨hj1, hj2⟩⟩, rfl⟩
    exact ⟨a, b, j, ha1, ha2, hb1, hb2, hj1, hj2, rfl⟩
  · rintro ⟨a, b, j, ha1, ha2, hb1, hb2, hj1, hj2, rfl⟩
    exact ⟨a, b, j, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨hj1, hj2⟩⟩, rfl⟩

/-- Every polynomial in `extMonoPolyFinset k K` has zero constant term. -/
theorem isZeroConstRatPoly_extMonoPolyFinset (k K : ℕ) :
    IsZeroConstRatPoly (extMonoPolyFinset k K) := by
  refine isZeroConstRatPoly_iff.mpr fun p hp ↦ ?_
  obtain ⟨_, _, j, -, -, -, -, hj1, -, rfl⟩ := mem_extMonoPolyFinset_iff.mp hp
  have hj0 : j ≠ 0 := by omega
  simp [hj0]

/-- Repaired polynomial family combining `extMonoPolyFinset k K` with all pairwise sums of its
elements. -/
noncomputable def repairedPolyFinset (k K : ℕ) : Finset (Polynomial ℚ) :=
  extMonoPolyFinset k K ∪
    (extMonoPolyFinset k K ×ˢ extMonoPolyFinset k K).image fun uv ↦ uv.1 + uv.2

/-- Definitional equation for `repairedPolyFinset`. -/
theorem repairedPolyFinset_def (k K : ℕ) :
    repairedPolyFinset k K =
      extMonoPolyFinset k K ∪
        (extMonoPolyFinset k K ×ˢ extMonoPolyFinset k K).image fun uv ↦ uv.1 + uv.2 :=
  id rfl

/-- Membership characterization for `repairedPolyFinset`. -/
theorem mem_repairedPolyFinset_iff {k K : ℕ} {p : Polynomial ℚ} :
    p ∈ repairedPolyFinset k K ↔
      p ∈ extMonoPolyFinset k K ∨
        ∃ u ∈ extMonoPolyFinset k K, ∃ v ∈ extMonoPolyFinset k K, u + v = p := by
  classical
  simp only [repairedPolyFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro (h | ⟨u, v, ⟨hu, hv⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (h | ⟨u, hu, v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, v, ⟨hu, hv⟩, rfl⟩

/-- Every polynomial in `repairedPolyFinset k K` has zero constant term. -/
theorem isZeroConstRatPoly_repairedPolyFinset (k K : ℕ) :
    IsZeroConstRatPoly (repairedPolyFinset k K) := by
  refine isZeroConstRatPoly_iff.mpr fun p hp ↦ ?_
  have hext := isZeroConstRatPoly_iff.mp (isZeroConstRatPoly_extMonoPolyFinset k K)
  rcases mem_repairedPolyFinset_iff.mp hp with h | ⟨u, hu, v, hv, rfl⟩
  · exact hext p h
  · rw [Polynomial.eval_add, hext u hu, hext v hv, add_zero]

attribute [irreducible] extMonoPolyFinset repairedPolyFinset

/-- Required power length `reqPowerLen s` for `s` inductive steps in the power-product grid
lemma. -/
@[expose] def reqPowerLen : ℕ → ℕ
  | 0 => 2
  | s + 1 => (2 * reqPowerLen s + 1) * reqPowerLen s

/-- Base case `reqPowerLen 0 = 2`. -/
@[simp, grind =]
theorem reqPowerLen_zero : reqPowerLen 0 = 2 := rfl

/-- Recursive step `reqPowerLen (s + 1) = (2 * reqPowerLen s + 1) * reqPowerLen s`. -/
@[simp, grind =]
theorem reqPowerLen_succ (s : ℕ) :
    reqPowerLen (s + 1) = (2 * reqPowerLen s + 1) * reqPowerLen s := rfl

/-- Every `reqPowerLen s` is positive (in fact at least `2`). -/
theorem reqPowerLen_pos (s : ℕ) : 0 < reqPowerLen s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [reqPowerLen_succ]
    positivity

private lemma reqPowerLen_le_succ (s : ℕ) : reqPowerLen s ≤ reqPowerLen (s + 1) := by
  rw [reqPowerLen_succ]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private lemma claimC2RepairedCond_symm {R B : Set ℕ+} {P : Finset (Polynomial ℚ)} {d : ℕ+}
    {k : ℕ} (h : ClaimC2RepairedCond B R P d k) : ClaimC2RepairedCond R B P d k := by
  obtain ⟨p, hp, q, hq, r, hr, hqr, hpq, hscal, hsum, hcol⟩ := claimC2RepairedCond_iff.mp h
  exact claimC2RepairedCond_iff.mpr ⟨p, hp, q, hq, r, hr, hqr, hpq, hscal, hsum, hcol.symm⟩

private lemma ext_monomial_mem {k K a b deg : ℕ}
    (ha1 : 1 ≤ a) (ha : a ≤ (k + 1) * (2 * k + 1))
    (hb1 : 1 ≤ b) (hb : b ≤ 2 * k + 1) (hd1 : 1 ≤ deg) (hd : deg ≤ K) :
    Polynomial.C ((a : ℚ) / (b : ℚ)) * Polynomial.X ^ deg ∈ extMonoPolyFinset k K :=
  mem_extMonoPolyFinset_iff.mpr ⟨a, b, deg, ha1, ha, hb1, hb, hd1, hd, rfl⟩

private lemma c2_repaired_contradiction {R B : Set ℕ+} (d : ℕ+) {k K : ℕ}
    (hnot : ¬ ClaimC2RepairedCond R B (repairedPolyFinset k K) d k)
    {c₁ : ℕ+} (hc₁ : (c₁ : ℕ) ≤ 2 * k + 1)
    {deg₁ deg₂ : ℕ} (hd₁1 : 1 ≤ deg₁) (hd₁₂ : deg₁ < deg₂) (hsum_deg : deg₁ + deg₂ ≤ K)
    (hcol : (c₁ * d ^ deg₁ ∈ R ∧ d ^ deg₂ ∈ B ∧ c₁ * d ^ (deg₁ + deg₂) ∈ R) ∨
      (c₁ * d ^ deg₁ ∈ B ∧ d ^ deg₂ ∈ R ∧ c₁ * d ^ (deg₁ + deg₂) ∈ B)) : False := by
  let p := Polynomial.C (((c₁ : ℕ) : ℚ) / 1) * Polynomial.X ^ deg₁
  let q := Polynomial.C ((1 : ℚ) / 1) * Polynomial.X ^ deg₂
  let r := Polynomial.C ((1 : ℚ) / ((c₁ : ℕ) : ℚ)) * Polynomial.X ^ (deg₂ - deg₁)
  have hk_bd : ∀ c : ℕ, c ≤ 2 * k + 1 → c ≤ (k + 1) * (2 * k + 1) := fun c hc ↦
    hc.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have hi_bd : ∀ i : ℕ+, (i : ℕ) ≤ k → ∀ c : ℕ, 1 ≤ c → c ≤ 2 * k + 1 →
      1 ≤ (i : ℕ) * c ∧ (i : ℕ) * c ≤ (k + 1) * (2 * k + 1) := by
    intro i hi c hc1 hc
    refine ⟨Nat.mul_pos i.pos hc1, ?_⟩
    calc
      (i : ℕ) * c ≤ k * (2 * k + 1) := Nat.mul_le_mul hi hc
      _ ≤ (k + 1) * (2 * k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have h1_le : 1 ≤ 2 * k + 1 := Nat.le_add_left 1 (2 * k)
  have hp_mem : p ∈ extMonoPolyFinset k K :=
    ext_monomial_mem c₁.pos (hk_bd _ hc₁) le_rfl h1_le hd₁1 (by omega)
  have hq_mem : q ∈ extMonoPolyFinset k K :=
    ext_monomial_mem le_rfl (hk_bd 1 h1_le) le_rfl h1_le (by omega) (by omega)
  have hr_mem : r ∈ extMonoPolyFinset k K :=
    ext_monomial_mem le_rfl (hk_bd 1 h1_le) c₁.pos hc₁ (by omega) (by omega)
  have hpq_eq : p * q = Polynomial.C (((c₁ : ℕ) : ℚ) / 1) * Polynomial.X ^ (deg₁ + deg₂) := by
    dsimp only [p, q]
    rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add]
    simp
  have hpq_mem : p * q ∈ extMonoPolyFinset k K := by
    rw [hpq_eq]
    exact ext_monomial_mem c₁.pos (hk_bd _ hc₁) le_rfl h1_le (by omega) hsum_deg
  have hqr_eq : q = p * r := by
    dsimp only [p, q, r]
    have hc₁0 : ((c₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₁.pos.ne'
    rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add]
    have hdeg_add : deg₁ + (deg₂ - deg₁) = deg₂ := by omega
    rw [hdeg_add]
    congr 2
    field_simp
  have hscal : ∀ i : ℕ+, (i : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * p ∈ repairedPolyFinset k K ∧
      Polynomial.C ((i : ℕ) : ℚ) * q ∈ repairedPolyFinset k K ∧
      Polynomial.C ((i : ℕ) : ℚ) * r ∈ repairedPolyFinset k K ∧
      Polynomial.C ((i : ℕ) : ℚ) * (p * q) ∈ repairedPolyFinset k K := by
    intro i hi
    have hi_c₁ := hi_bd i hi _ c₁.pos hc₁
    have hi_1 := hi_bd i hi 1 le_rfl h1_le
    have hCp : Polynomial.C ((i : ℕ) : ℚ) * p =
        Polynomial.C ((((i : ℕ) * (c₁ : ℕ) : ℕ) : ℚ) / 1) * Polynomial.X ^ deg₁ := by
      dsimp only [p]; push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; ring_nf
    have hCq : Polynomial.C ((i : ℕ) : ℚ) * q =
        Polynomial.C ((((i : ℕ) * 1 : ℕ) : ℚ) / 1) * Polynomial.X ^ deg₂ := by
      dsimp only [q]; push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; ring_nf
    have hCr : Polynomial.C ((i : ℕ) : ℚ) * r =
        Polynomial.C ((((i : ℕ) * 1 : ℕ) : ℚ) / ((c₁ : ℕ) : ℚ)) *
          Polynomial.X ^ (deg₂ - deg₁) := by
      dsimp only [r]; push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; ring_nf
    have hCpq : Polynomial.C ((i : ℕ) : ℚ) * (p * q) =
        Polynomial.C ((((i : ℕ) * (c₁ : ℕ) : ℕ) : ℚ) / 1) * Polynomial.X ^ (deg₁ + deg₂) := by
      rw [hpq_eq]; push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; ring_nf
    refine ⟨mem_repairedPolyFinset_iff.mpr (Or.inl ?_),
      mem_repairedPolyFinset_iff.mpr (Or.inl ?_),
      mem_repairedPolyFinset_iff.mpr (Or.inl ?_),
      mem_repairedPolyFinset_iff.mpr (Or.inl ?_)⟩
    · rw [hCp]; exact ext_monomial_mem hi_c₁.1 hi_c₁.2 le_rfl h1_le hd₁1 (by omega)
    · rw [hCq]; exact ext_monomial_mem hi_1.1 hi_1.2 le_rfl h1_le (by omega) (by omega)
    · rw [hCr]; exact ext_monomial_mem hi_1.1 hi_1.2 c₁.pos hc₁ (by omega) (by omega)
    · rw [hCpq]; exact ext_monomial_mem hi_c₁.1 hi_c₁.2 le_rfl h1_le (by omega) hsum_deg
  have hsum : ∀ i j : ℕ+, (i : ℕ) ≤ k → (j : ℕ) ≤ k →
      Polynomial.C ((i : ℕ) : ℚ) * r + Polynomial.C ((j : ℕ) : ℚ) * p ∈
        repairedPolyFinset k K := by
    intro i j hi hj
    have hir : Polynomial.C ((i : ℕ) : ℚ) * r ∈ extMonoPolyFinset k K := by
      have hi_1 := hi_bd i hi 1 le_rfl h1_le
      have hCr : Polynomial.C ((i : ℕ) : ℚ) * r =
          Polynomial.C ((((i : ℕ) * 1 : ℕ) : ℚ) / ((c₁ : ℕ) : ℚ)) *
            Polynomial.X ^ (deg₂ - deg₁) := by
        dsimp only [r]; push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; ring_nf
      rw [hCr]
      exact ext_monomial_mem hi_1.1 hi_1.2 c₁.pos hc₁ (by omega) (by omega)
    have hjp : Polynomial.C ((j : ℕ) : ℚ) * p ∈ extMonoPolyFinset k K := by
      have hj_c₁ := hi_bd j hj _ c₁.pos hc₁
      have hCp : Polynomial.C ((j : ℕ) : ℚ) * p =
          Polynomial.C ((((j : ℕ) * (c₁ : ℕ) : ℕ) : ℚ) / 1) * Polynomial.X ^ deg₁ := by
        dsimp only [p]; push_cast; rw [← mul_assoc, ← Polynomial.C_mul]; ring_nf
      rw [hCp]
      exact ext_monomial_mem hj_c₁.1 hj_c₁.2 le_rfl h1_le hd₁1 (by omega)
    exact mem_repairedPolyFinset_iff.mpr (Or.inr ⟨_, hir, _, hjp, rfl⟩)
  have hpv : (((c₁ * d ^ deg₁ : ℕ+) : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ) := by
    dsimp only [p]; simp
  have hqv : (((d ^ deg₂ : ℕ+) : ℕ) : ℚ) = q.eval ((d : ℕ) : ℚ) := by
    dsimp only [q]; simp
  have hpqv : (((c₁ * d ^ (deg₁ + deg₂) : ℕ+) : ℕ) : ℚ) = (p * q).eval ((d : ℕ) : ℚ) := by
    rw [hpq_eq]; simp
  apply hnot
  refine claimC2RepairedCond_iff.mpr ⟨p, mem_repairedPolyFinset_iff.mpr (Or.inl hp_mem),
    q, mem_repairedPolyFinset_iff.mpr (Or.inl hq_mem),
    r, mem_repairedPolyFinset_iff.mpr (Or.inl hr_mem),
    hqr_eq, mem_repairedPolyFinset_iff.mpr (Or.inl hpq_mem), hscal, hsum, ?_⟩
  rcases hcol with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨⟨_, h1, hpv⟩, ⟨_, h2, hqv⟩, ⟨_, h3, hpqv⟩⟩
  · exact Or.inr ⟨⟨_, h1, hpv⟩, ⟨_, h2, hqv⟩, ⟨_, h3, hpqv⟩⟩

private lemma base_one_color_aux {R B : Set ℕ+} (hcov : R ∪ B = Set.univ) (d : ℕ+) {k : ℕ}
    (hnot : ¬ ClaimC2RepairedCond R B (repairedPolyFinset k (reqPowerLen (2 * k + 1))) d k)
    (hd1 : d ∈ R) :
    ∃ u : ℕ+, (u : ℕ) * reqPowerLen (2 * k) ≤ reqPowerLen (2 * k + 1) ∧
      ((∀ c : ℕ+, (c : ℕ) ≤ 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (2 * k) →
          c * d ^ ((u : ℕ) * (t : ℕ)) ∈ R) ∨
       (∀ c : ℕ+, (c : ℕ) ≤ 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (2 * k) →
          c * d ^ ((u : ℕ) * (t : ℕ)) ∈ B)) := by
  let L := reqPowerLen (2 * k)
  let K := reqPowerLen (2 * k + 1)
  have hK : K = (2 * L + 1) * L := reqPowerLen_succ (2 * k)
  by_cases hall : ∀ t : ℕ+, (t : ℕ) ≤ L → d ^ (t : ℕ) ∈ R
  · refine ⟨1, ?_, Or.inl fun c hc t ht ↦ ?_⟩
    · change 1 * L ≤ K
      rw [one_mul, hK]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · have hc1_val : (c : ℕ) = 1 := by have := c.pos; change (c : ℕ) ≤ 1 at hc; omega
      have hc1 : c = 1 := PNat.eq hc1_val
      subst hc1
      simpa using hall t ht
  · push Not at hall
    obtain ⟨i, hiL, hi_notR⟩ := hall
    have hi2 : 2 ≤ (i : ℕ) := by
      by_contra hlt
      have hi1_val : (i : ℕ) = 1 := by have := i.pos; omega
      have hi1 : i = 1 := PNat.eq hi1_val
      subst hi1
      exact hi_notR (by simpa using hd1)
    have hiB : d ^ (i : ℕ) ∈ B := (hcov.symm ▸ Set.mem_univ _).resolve_left hi_notR
    have htail : ∀ j : ℕ, (i : ℕ) ≤ j → j ≤ K → d ^ j ∈ B := by
      intro j hij hjK
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases heq : (i : ℕ) = j + 1
        · exact heq ▸ hiB
        · have hjB : d ^ j ∈ B := ih (by omega) (by omega)
          by_contra hj1_notB
          have hj1R : d ^ (j + 1) ∈ R :=
            (hcov.symm ▸ Set.mem_univ (d ^ (j + 1))).resolve_right hj1_notB
          have hd1' : (1 : ℕ+) * d ^ 1 ∈ R := by simpa using hd1
          have hdj1' : (1 : ℕ+) * d ^ (1 + j) ∈ R := by
            rw [one_mul, add_comm]
            exact hj1R
          exact c2_repaired_contradiction d hnot (c₁ := 1)
            (by rw [PNat.val_ofNat]; omega) (deg₁ := 1) (deg₂ := j) le_rfl (by omega)
            (by omega) (Or.inl ⟨hd1', hjB, hdj1'⟩)
    let u : ℕ+ := ⟨2 * L + 1, Nat.succ_pos _⟩
    refine ⟨u, by change (2 * L + 1) * L ≤ K; rw [hK], Or.inr fun c hc t ht ↦ ?_⟩
    have hc1_val : (c : ℕ) = 1 := by have := c.pos; change (c : ℕ) ≤ 1 at hc; omega
    have hc1 : c = 1 := PNat.eq hc1_val
    subst hc1
    have hut_ge : (i : ℕ) ≤ (u : ℕ) * (t : ℕ) := by
      have ht1 : 1 ≤ (t : ℕ) := t.pos
      have h2L : (i : ℕ) ≤ 2 * L + 1 := by omega
      calc
        (i : ℕ) ≤ 2 * L + 1 := h2L
        _ = (u : ℕ) * 1 := (Nat.mul_one _).symm
        _ ≤ (u : ℕ) * (t : ℕ) := Nat.mul_le_mul_left _ ht1
    have hut_le : (u : ℕ) * (t : ℕ) ≤ K := by
      change (2 * L + 1) * (t : ℕ) ≤ K
      rw [hK]
      exact Nat.mul_le_mul_left _ ht
    simpa using htail ((u : ℕ) * (t : ℕ)) hut_ge hut_le

private lemma step_extend_color_aux {R B : Set ℕ+} (hcov : R ∪ B = Set.univ) (d : ℕ+) {k K : ℕ}
    (hnot : ¬ ClaimC2RepairedCond R B (repairedPolyFinset k K) d k)
    {m s' : ℕ} (hm1 : 1 ≤ m) (hm_le : m + 1 ≤ 2 * k + 1)
    {u : ℕ+} (huK : (u : ℕ) * reqPowerLen (s' + 1) ≤ K)
    (hIH : ∀ c : ℕ+, (c : ℕ) ≤ m → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (s' + 1) →
      c * d ^ ((u : ℕ) * (t : ℕ)) ∈ R) :
    ∃ u' : ℕ+, (u' : ℕ) * reqPowerLen s' ≤ K ∧
      ∀ c : ℕ+, (c : ℕ) ≤ m + 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen s' →
        c * d ^ ((u' : ℕ) * (t : ℕ)) ∈ R := by
  let L' := reqPowerLen s'
  let L := reqPowerLen (s' + 1)
  have hL : L = (2 * L' + 1) * L' := reqPowerLen_succ s'
  let c₀ : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  by_cases hall : ∀ t : ℕ+, (t : ℕ) ≤ L' → c₀ * d ^ ((u : ℕ) * (t : ℕ)) ∈ R
  · refine ⟨u, (Nat.mul_le_mul_left _ (reqPowerLen_le_succ s')).trans huK, fun c hc t ht ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hc with hlt | heq
    · exact hIH c (by omega) t (ht.trans (reqPowerLen_le_succ s'))
    · have hcc₀ : c = c₀ := PNat.eq heq
      subst hcc₀
      exact hall t ht
  · push Not at hall
    obtain ⟨i, hiL', hi_notR⟩ := hall
    have hiB : c₀ * d ^ ((u : ℕ) * (i : ℕ)) ∈ B :=
      (hcov.symm ▸ Set.mem_univ _).resolve_left hi_notR
    have htail : ∀ t : ℕ, 2 * (i : ℕ) + 1 ≤ t → t ≤ L →
        c₀ * d ^ ((u : ℕ) * t) ∈ R := by
      intro t hit htL
      by_contra ht_notR
      have htB : c₀ * d ^ ((u : ℕ) * t) ∈ B :=
        (hcov.symm ▸ Set.mem_univ _).resolve_left ht_notR
      have hti_pos : 0 < t - (i : ℕ) := by omega
      have hti_le : t - (i : ℕ) ≤ L := by omega
      have h1R : d ^ ((u : ℕ) * (t - (i : ℕ))) ∈ R := by
        simpa using hIH 1 hm1 ⟨t - (i : ℕ), hti_pos⟩ hti_le
      have hc₀_le : (c₀ : ℕ) ≤ 2 * k + 1 := hm_le
      have hd₁1 : 1 ≤ (u : ℕ) * (i : ℕ) := Nat.mul_pos u.pos i.pos
      have hd₁₂ : (u : ℕ) * (i : ℕ) < (u : ℕ) * (t - (i : ℕ)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) u.pos
      have hadd : (u : ℕ) * (i : ℕ) + (u : ℕ) * (t - (i : ℕ)) = (u : ℕ) * t := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hsum_deg : (u : ℕ) * (i : ℕ) + (u : ℕ) * (t - (i : ℕ)) ≤ K := by
        rw [hadd]
        exact (Nat.mul_le_mul_left _ htL).trans huK
      have hprodB : c₀ * d ^ ((u : ℕ) * (i : ℕ) + (u : ℕ) * (t - (i : ℕ))) ∈ B := by
        rw [hadd]
        exact htB
      exact c2_repaired_contradiction d hnot hc₀_le hd₁1 hd₁₂ hsum_deg
        (Or.inr ⟨hiB, h1R, hprodB⟩)
    let u' : ℕ+ := u * ⟨2 * L' + 1, Nat.succ_pos _⟩
    have hu'K : (u' : ℕ) * L' ≤ K := by
      change ((u : ℕ) * (2 * L' + 1)) * L' ≤ K
      rw [Nat.mul_assoc, ← hL]
      exact huK
    refine ⟨u', hu'K, fun c hc t' ht' ↦ ?_⟩
    let t : ℕ := (2 * L' + 1) * (t' : ℕ)
    have ht_le : t ≤ L := by
      rw [hL]
      exact Nat.mul_le_mul_left _ ht'
    have hmul_eq : (u' : ℕ) * (t' : ℕ) = (u : ℕ) * t := by
      change ((u : ℕ) * (2 * L' + 1)) * (t' : ℕ) = (u : ℕ) * ((2 * L' + 1) * (t' : ℕ))
      rw [Nat.mul_assoc]
    rw [hmul_eq]
    rcases Nat.lt_or_eq_of_le hc with hlt | heq
    · have ht_pos : 0 < t := Nat.mul_pos (Nat.succ_pos _) t'.pos
      exact hIH c (by omega) ⟨t, ht_pos⟩ ht_le
    · have hcc₀ : c = c₀ := PNat.eq heq
      subst hcc₀
      have hit : 2 * (i : ℕ) + 1 ≤ t := by
        have ht'1 : 1 ≤ (t' : ℕ) := t'.pos
        calc
          2 * (i : ℕ) + 1 ≤ 2 * L' + 1 := by omega
          _ = (2 * L' + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (2 * L' + 1) * (t' : ℕ) := Nat.mul_le_mul_left _ ht'1
      exact htail t hit ht_le

/-- If `¬ ClaimC2RepairedCond R B (repairedPolyFinset k K) d k` for
`K = reqPowerLen (2 * k + 1)`, then there exists `e : ℕ+` evaluated from `extMonoPolyFinset k K`
at `d` such that `HasMonoPowerProdPair k R e ∨ HasMonoPowerProdPair k B e`. -/
theorem claim_c3_repaired {R B : Set ℕ+} (hcov : R ∪ B = Set.univ) (d : ℕ+) (k : ℕ)
    (hnot : ¬ ClaimC2RepairedCond R B (repairedPolyFinset k (reqPowerLen (2 * k + 1))) d k) :
    ∃ e : ℕ+, (∃ p ∈ extMonoPolyFinset k (reqPowerLen (2 * k + 1)),
        ((e : ℕ) : ℚ) = p.eval ((d : ℕ) : ℚ)) ∧
      (HasMonoPowerProdPair k R e ∨ HasMonoPowerProdPair k B e) := by
  let K := reqPowerLen (2 * k + 1)
  have hbase : ∃ u : ℕ+, (u : ℕ) * reqPowerLen (2 * k) ≤ K ∧
      ((∀ c : ℕ+, (c : ℕ) ≤ 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (2 * k) →
          c * d ^ ((u : ℕ) * (t : ℕ)) ∈ R) ∨
       (∀ c : ℕ+, (c : ℕ) ≤ 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (2 * k) →
          c * d ^ ((u : ℕ) * (t : ℕ)) ∈ B)) := by
    rcases hcov.symm ▸ Set.mem_univ d with hdR | hdB
    · exact base_one_color_aux hcov d hnot hdR
    · obtain ⟨u, huK, hdisj⟩ :=
        base_one_color_aux (Set.union_comm R B ▸ hcov) d
          (fun h ↦ hnot (claimC2RepairedCond_symm h)) hdB
      exact ⟨u, huK, hdisj.symm⟩
  have hind : ∀ r : ℕ, r ≤ 2 * k →
      ∃ u : ℕ+, (u : ℕ) * reqPowerLen (2 * k - r) ≤ K ∧
        ((∀ c : ℕ+, (c : ℕ) ≤ r + 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (2 * k - r) →
            c * d ^ ((u : ℕ) * (t : ℕ)) ∈ R) ∨
         (∀ c : ℕ+, (c : ℕ) ≤ r + 1 → ∀ t : ℕ+, (t : ℕ) ≤ reqPowerLen (2 * k - r) →
            c * d ^ ((u : ℕ) * (t : ℕ)) ∈ B)) := by
    intro r hr
    induction r with
    | zero => simpa using hbase
    | succ r ih =>
      obtain ⟨u, huK, hdisj⟩ := ih (by omega)
      have hs : 2 * k - r = (2 * k - (r + 1)) + 1 := by omega
      rw [hs] at huK hdisj
      rcases hdisj with hR | hB
      · obtain ⟨u', hu'K, hR'⟩ := step_extend_color_aux hcov d hnot
          (m := r + 1) (s' := 2 * k - (r + 1)) (Nat.succ_pos _) (by omega) huK hR
        exact ⟨u', hu'K, Or.inl hR'⟩
      · obtain ⟨u', hu'K, hB'⟩ := step_extend_color_aux (Set.union_comm R B ▸ hcov) d
          (fun h ↦ hnot (claimC2RepairedCond_symm h))
          (m := r + 1) (s' := 2 * k - (r + 1)) (Nat.succ_pos _) (by omega) huK hB
        exact ⟨u', hu'K, Or.inr hB'⟩
  obtain ⟨u, huK, hdisj⟩ := hind (2 * k) le_rfl
  rw [Nat.sub_self, reqPowerLen_zero] at huK hdisj
  let e : ℕ+ := d ^ (u : ℕ)
  have hu1 : 1 ≤ (u : ℕ) := u.pos
  have hu_le : (u : ℕ) ≤ K := (Nat.le_mul_of_pos_right (u : ℕ) (by norm_num)).trans huK
  let pe := Polynomial.C ((1 : ℚ) / 1) * Polynomial.X ^ (u : ℕ)
  have hpe_mem : pe ∈ extMonoPolyFinset k K :=
    ext_monomial_mem le_rfl (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos _))
      le_rfl (Nat.le_add_left 1 (2 * k)) hu1 hu_le
  have hpe_eval : ((e : ℕ) : ℚ) = pe.eval ((d : ℕ) : ℚ) := by
    dsimp only [e, pe]; simp
  refine ⟨e, ⟨pe, hpe_mem, hpe_eval⟩, ?_⟩
  rcases hdisj with hR | hB
  · refine Or.inl (hasMonoPowerProdPair_iff.mpr fun i hi ↦ ?_)
    have h1 := hR i hi 1 (by norm_num)
    have h2 := hR i hi 2 (by norm_num)
    simp only [PNat.val_ofNat, mul_one] at h1
    change i * d ^ ((u : ℕ) * 2) ∈ R at h2
    rw [pow_mul] at h2
    exact ⟨h1, h2⟩
  · refine Or.inr (hasMonoPowerProdPair_iff.mpr fun i hi ↦ ?_)
    have h1 := hB i hi 1 (by norm_num)
    have h2 := hB i hi 2 (by norm_num)
    simp only [PNat.val_ofNat, mul_one] at h1
    change i * d ^ ((u : ℕ) * 2) ∈ B at h2
    rw [pow_mul] at h2
    exact ⟨h1, h2⟩

private lemma hasMonoSumProdProg_of_hasMonoPowerProdPair {k : ℕ} {S : Set ℕ+} {e : ℕ+}
    (h : HasMonoPowerProdPair k S e) : HasMonoSumProdProg k S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine hasMonoSumProdProg_iff.mpr ⟨e, e, ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · simpa using (h 1 (by norm_num)).1
    · simpa using (h 1 (by norm_num)).1
    · have h2 := (h 1 (by norm_num)).2
      rwa [one_mul, sq] at h2
    · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rw [pnatAddNatMul_zero]
      simpa using (h 1 (by norm_num)).1
  · have h1 := h 1 (by change 1 ≤ 2 * k + 1; omega)
    have h2 := h 2 (by change 2 ≤ 2 * k + 1; omega)
    refine hasMonoSumProdProg_iff.mpr ⟨e, 2 * e, ?_, h2.1, ?_, fun i hi ↦ ?_⟩
    · simpa using h1.1
    · have hmul : e * (2 * e) = 2 * e ^ 2 := by
        apply PNat.eq
        simp only [PNat.mul_coe, PNat.pow_coe]
        ring
      rw [hmul]
      exact h2.2
    · let c : ℕ+ := ⟨2 * i + 1, Nat.succ_pos _⟩
      have hc : (c : ℕ) ≤ 2 * k + 1 := by change 2 * i + 1 ≤ 2 * k + 1; omega
      have heq : pnatAddNatMul e (2 * e) i = c * e := by
        apply PNat.eq
        simp only [coe_pnatAddNatMul, PNat.mul_coe]
        change (e : ℕ) + i * (2 * (e : ℕ)) = (2 * i + 1) * (e : ℕ)
        ring
      rw [heq]
      exact (h c hc).1

/-- For every binary cover `R ∪ B = Set.univ` of `ℕ+` and every `k : ℕ`, either `R` or `B`
contains a monochromatic configuration `{x, y, x * y, x + i * y : i ≤ k}`, proved via
polynomial distribution. -/
theorem theorem_t1_first_proof {R B : Set ℕ+} (hcov : R ∪ B = Set.univ) (k : ℕ) :
    HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B := by
  by_cases hR : R.IsAddPiecewiseSyndeticSet
  · by_cases hB : B.IsAddPiecewiseSyndeticSet
    · let K := reqPowerLen (2 * k + 1)
      let P := repairedPolyFinset k K
      obtain ⟨a₀, ha₀R, a₁, ha₁B, d, ha₀, ha₁⟩ :=
        claim_common_step_size hR hB (isZeroConstRatPoly_repairedPolyFinset k K)
      by_cases hc2 : ClaimC2RepairedCond R B P d k
      · obtain ⟨p, hp, q, hq, r, hr, hqr, hpq, hscal, hsum, hcol⟩ :=
          claimC2RepairedCond_iff.mp hc2
        exact claim_c2_repaired hcov ha₀R ha₁B ha₀ ha₁ hp hq hr hqr hpq hscal hsum hcol
      · obtain ⟨e, -, hpair⟩ := claim_c3_repaired hcov d k hc2
        rcases hpair with hR' | hB'
        · exact Or.inl (hasMonoSumProdProg_of_hasMonoPowerProdPair hR')
        · exact Or.inr (hasMonoSumProdProg_of_hasMonoPowerProdPair hB')
    · obtain ⟨x, y, hpat⟩ :=
        (claim_c1 hcov (isZeroConstIntPoly_linearIntPolyFinset k)).2 hB
      exact Or.inl ((exists_containsFullIntPolyPattern_linear_iff k R).mp ⟨x, y, hpat⟩)
  · obtain ⟨x, y, hpat⟩ :=
      (claim_c1 hcov (isZeroConstIntPoly_linearIntPolyFinset k)).1 hR
    exact Or.inr ((exists_containsFullIntPolyPattern_linear_iff k B).mp ⟨x, y, hpat⟩)

/-- Boolean two-coloring formulation of the monochromatic sum-product progression theorem via
polynomial distribution. -/
theorem theorem_t1_first_proof_bool (c : ℕ+ → Bool) (k : ℕ) :
    HasMonoSumProdProg k {n : ℕ+ | c n = true} ∨
      HasMonoSumProdProg k {n : ℕ+ | c n = false} := by
  have hcov : {n : ℕ+ | c n = true} ∪ {n : ℕ+ | c n = false} = Set.univ := by
    ext n
    cases c n <;> simp
  exact theorem_t1_first_proof hcov k

/-- `Fin 2` coloring formulation of the monochromatic sum-product progression theorem via
polynomial distribution. -/
theorem theorem_t1_first_proof_fin2 (c : ℕ+ → Fin 2) (k : ℕ) :
    ∃ col : Fin 2, HasMonoSumProdProg k {n : ℕ+ | c n = col} := by
  have hcov : {n : ℕ+ | c n = 0} ∪ {n : ℕ+ | c n = 1} = Set.univ := by
    ext n
    have h01 : c n = 0 ∨ c n = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  rcases theorem_t1_first_proof hcov k with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

end Papers.arxiv_2512_09598
