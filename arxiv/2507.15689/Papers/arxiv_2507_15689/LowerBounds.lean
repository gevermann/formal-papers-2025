module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Example 2 and Non-Elementary Uniform Interpolant Lower Bounds

This module formalizes:
1. Example 2 (`main.tex:298--310`): both a counterexample to the literal role-inclusion
   orientation `{r ⊑ s_i, s_i ⊑ s'_i}` stated in `main.tex:299` (under which `C` and `D` are
   jointly `Σ`-bisimilarly consistent and `E` is not an interpolant) and the sharp repaired
   statement under `{r ⊑ s'_i, s'_i ⊑ s_i}` (where `C, D` are not jointly consistent, `E` is an
   `ALC(Σ)` interpolant, and no single-role `∃s'_i.F` is an interpolant for `k ≥ 2`).
2. Theorem 3 (`thm:uniform`, `main.tex:324--340`): non-elementary lower bound `Tower(n - 2)` on
   the size of `(Σ, n)`-uniform ALC interpolants under an ALCH ontology.
3. Theorem 7 (`thm:uniform2`, `main.tex:497--502`): non-elementary lower bound `Tower(n - 2)` on
   the size of `(Σ, n)`-uniform ALC interpolants of an ALCQ concept.

## Main results

* `Papers.arxiv_2507_15689.example2_literal_jointly_consistent`,
  `Papers.arxiv_2507_15689.example2_literal_not_interpolant`: counterexample to the literal
  orientation in Example 2.
* `Papers.arxiv_2507_15689.example2_repaired_interpolant`,
  `Papers.arxiv_2507_15689.example2_repaired_not_jointly_consistent`,
  `Papers.arxiv_2507_15689.example2_repaired_no_single_exists_interpolant`: repaired Example 2.
* `Papers.arxiv_2507_15689.thm_uniform`: Theorem 3 (`thm:uniform`).
* `Papers.arxiv_2507_15689.thm_uniform2`: Theorem 7 (`thm:uniform2`).
-/

public section

namespace Papers.arxiv_2507_15689

universe u

/-! ### Example 2 (`main.tex:298--310`) -/

/-- Concept name `B = 0` in Example 2. -/
def ex2ConceptB : ℕ := 0

/-- Concept name `A_i = i + 1` in Example 2. -/
def ex2ConceptA (i : ℕ) : ℕ := i + 1

/-- Role name `r = 0` in Example 2. -/
def ex2RoleR : ℕ := 0

/-- Role name `s_i = 2 * i + 1` in Example 2. -/
def ex2RoleS (i : ℕ) : ℕ := 2 * i + 1

/-- Role name `s'_i = 2 * i + 2` in Example 2. -/
def ex2RoleS' (i : ℕ) : ℕ := 2 * i + 2

/-- Signature `Σ = {s'_i, A_i | i < k}` in Example 2. -/
def example2Sig (k : ℕ) : Signature ℕ ℕ where
  concepts := {c | ∃ i < k, c = ex2ConceptA i}
  roles := {r | ∃ i < k, r = ex2RoleS' i}

/-- Literal ontology `O = {r ⊑ s_i, s_i ⊑ s'_i | i < k}` from `main.tex:299`. -/
def example2LiteralOntology (k : ℕ) : ALCHOntology ℕ ℕ where
  cis := ∅
  ris := (Finset.range k).image (fun i => ⟨ex2RoleR, ex2RoleS i⟩) ∪
    (Finset.range k).image (fun i => ⟨ex2RoleS i, ex2RoleS' i⟩)
  cis_isALC := by simp

/-- Repaired ontology `O' = {r ⊑ s'_i, s'_i ⊑ s_i | i < k}` for Example 2. -/
def example2RepairedOntology (k : ℕ) : ALCHOntology ℕ ℕ where
  cis := ∅
  ris := (Finset.range k).image (fun i => ⟨ex2RoleR, ex2RoleS' i⟩) ∪
    (Finset.range k).image (fun i => ⟨ex2RoleS' i, ex2RoleS i⟩)
  cis_isALC := by simp

/-- Concept `C = ∃r.B ⊓ ∀r.(B → ⊔_{i < k} A_i)` from Example 2. -/
def example2C (k : ℕ) : Concept ℕ ℕ :=
  .and (.existsRole ex2RoleR (.atom ex2ConceptB))
    (.forallRole ex2RoleR (.imp (.atom ex2ConceptB)
      (.bigOr ((List.range k).map (fun i => .atom (ex2ConceptA i))))))

/-- Concept `D = ⊓_{i < k} ∀s_i. ¬A_i` from Example 2. -/
def example2D (k : ℕ) : Concept ℕ ℕ :=
  .bigAnd ((List.range k).map (fun i => .forallRole (ex2RoleS i) (.neg (.atom (ex2ConceptA i)))))

/-- Candidate interpolant `E = ⊔_{i < k} ∃s'_i. A_i` from Example 2. -/
def example2E (k : ℕ) : Concept ℕ ℕ :=
  .bigOr ((List.range k).map (fun i => .existsRole (ex2RoleS' i) (.atom (ex2ConceptA i))))

private abbrev ex2Model1 (k : ℕ) : Interpretation.{0} ℕ ℕ where
  Domain := Bool
  nonempty := ⟨false⟩
  interpC A := {b | b = true ∧ (A = ex2ConceptB ∨ A = ex2ConceptA 0)}
  interpR r x y :=
    x = false ∧ y = true ∧
      (r = ex2RoleR ∨ (∃ i < k, r = ex2RoleS i) ∨ (∃ i < k, r = ex2RoleS' i))

private abbrev ex2Model2 (k : ℕ) : Interpretation.{0} ℕ ℕ where
  Domain := Bool
  nonempty := ⟨false⟩
  interpC A := {b | b = true ∧ A = ex2ConceptA 0}
  interpR r x y := x = false ∧ y = true ∧ (∃ i < k, r = ex2RoleS' i)

/-- Counterexample to the literal orientation of Example 2 (`main.tex:299--306`): under
`O = {r ⊑ s_i, s_i ⊑ s'_i | i < k}`, the concepts `C` and `D` are jointly `Σ`-bisimilarly
consistent for every `k ≥ 1`. -/
theorem example2_literal_jointly_consistent {k : ℕ} (hk : 1 ≤ k) :
    JointlyBisimConsistentALCH.{u} (example2LiteralOntology k)
      (example2C k) (example2D k) (example2Sig k) := by
  rw [jointlyBisimConsistentALCH_iff]
  let I₁ := Interpretation.ulift.{0, u} (ex2Model1 k)
  let I₂ := Interpretation.ulift.{0, u} (ex2Model2 k)
  have hI₁ : (ex2Model1 k).ModelsALCH (example2LiteralOntology k) := by
    refine ⟨by simp [example2LiteralOntology], fun ri hri => ?_⟩
    rw [Interpretation.satisfiesRI_iff]
    intro x y hxy
    simp only [example2LiteralOntology, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hri
    rcases hri with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨hxy.1, hxy.2.1, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩
    · exact ⟨hxy.1, hxy.2.1, Or.inr (Or.inr ⟨i, hi, rfl⟩)⟩
  have hI₂ : (ex2Model2 k).ModelsALCH (example2LiteralOntology k) := by
    refine ⟨by simp [example2LiteralOntology], fun ri hri => ?_⟩
    rw [Interpretation.satisfiesRI_iff]
    intro x y hxy
    simp only [example2LiteralOntology, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hri
    rcases hri with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases hxy.2.2 with ⟨j, _, hj⟩
      simp [ex2RoleR, ex2RoleS'] at hj
    · rcases hxy.2.2 with ⟨j, _, hj⟩
      simp only [ex2RoleS, ex2RoleS'] at hj
      omega
  have hC₁ : (false : (ex2Model1 k).Domain) ∈ (example2C k).eval (ex2Model1 k) := by
    rw [example2C, Concept.eval_and]
    refine ⟨?_, ?_⟩
    · rw [Concept.mem_eval_existsRole]
      refine ⟨true, ⟨rfl, rfl, Or.inl rfl⟩, ?_⟩
      rw [Concept.eval_atom]
      exact ⟨rfl, Or.inl rfl⟩
    · rw [Concept.mem_eval_forallRole]
      intro e he
      rw [Concept.mem_eval_imp]
      intro _
      rw [Concept.mem_eval_bigOr]
      refine ⟨.atom (ex2ConceptA 0),
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [Concept.eval_atom]
      exact ⟨he.2.1, Or.inr rfl⟩
  have hD₂ : (false : (ex2Model2 k).Domain) ∈ (example2D k).eval (ex2Model2 k) := by
    rw [example2D, Concept.mem_eval_bigAnd]
    intro E hE
    rcases List.mem_map.mp hE with ⟨i, _, rfl⟩
    rw [Concept.mem_eval_forallRole]
    intro e he
    rcases he.2.2 with ⟨j, _, hj⟩
    simp only [ex2RoleS, ex2RoleS'] at hj
    omega
  have hB : Bisimilar (example2Sig k) I₁ (Interpretation.uliftPt.{0, u} (ex2Model1 k) false)
      I₂ (Interpretation.uliftPt.{0, u} (ex2Model2 k) false) := by
    rw [bisimilar_iff]
    refine ⟨fun x y => Interpretation.uliftDown.{0, u} (ex2Model1 k) x =
        Interpretation.uliftDown.{0, u} (ex2Model2 k) y, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro x y hxy A hA
      rcases hA with ⟨i, _, rfl⟩
      rw [Interpretation.mem_ulift_interpC, Interpretation.mem_ulift_interpC, hxy]
      simp [ex2Model1, ex2Model2, ex2ConceptA, ex2ConceptB]
    · intro x y hxy r hr x' hx'
      rcases hr with ⟨i, hi, rfl⟩
      rw [Interpretation.ulift_interpR] at hx'
      refine ⟨Interpretation.uliftPt.{0, u} (ex2Model2 k)
        (Interpretation.uliftDown.{0, u} (ex2Model1 k) x'), ?_, ?_⟩
      · rw [Interpretation.ulift_interpR, Interpretation.uliftDown_uliftPt]
        exact ⟨hxy ▸ hx'.1, hx'.2.1, ⟨i, hi, rfl⟩⟩
      · rw [Interpretation.uliftDown_uliftPt]
    · intro x y hxy r hr y' hy'
      rcases hr with ⟨i, hi, rfl⟩
      rw [Interpretation.ulift_interpR] at hy'
      refine ⟨Interpretation.uliftPt.{0, u} (ex2Model1 k)
        (Interpretation.uliftDown.{0, u} (ex2Model2 k) y'), ?_, ?_⟩
      · rw [Interpretation.ulift_interpR, Interpretation.uliftDown_uliftPt]
        exact ⟨hxy.symm ▸ hy'.1, hy'.2.1, Or.inr (Or.inr ⟨i, hi, rfl⟩)⟩
      · rw [Interpretation.uliftDown_uliftPt]
  refine ⟨I₁, I₂, Interpretation.uliftPt.{0, u} (ex2Model1 k) false,
    Interpretation.uliftPt.{0, u} (ex2Model2 k) false,
    Interpretation.modelsALCH_ulift hI₁, Interpretation.modelsALCH_ulift hI₂,
    (Interpretation.mem_eval_uliftPt (ex2Model1 k) (example2C k) false).mpr hC₁,
    (Interpretation.mem_eval_uliftPt (ex2Model2 k) (example2D k) false).mpr hD₂, hB⟩

/-- Under the literal ontology of Example 2 (`main.tex:299`), no `ALC(Σ)` interpolant exists for
`O ⊨ C ⊑ ¬D`, and in particular `E = ⊔_{i < k} ∃s'_i.A_i` is not an interpolant. -/
theorem example2_literal_not_interpolant {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsALCInterpolantALCH.{u} (example2LiteralOntology k)
      (example2C k) (.neg (example2D k)) (example2Sig k) (example2E k) := by
  intro hInt
  have hnot := not_jointlyBisimConsistentALCH_of_interpolant hInt
  rw [jointlyBisimConsistentALCH_iff] at hnot
  have hcon := example2_literal_jointly_consistent.{u} hk
  rw [jointlyBisimConsistentALCH_iff] at hcon
  rcases hcon with ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC, hD, hB⟩
  exact hnot ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC, by simpa using hD, hB⟩

/-- Under the repaired ontology `O' = {r ⊑ s'_i, s'_i ⊑ s_i | i < k}`, `E = ⊔_{i < k} ∃s'_i.A_i`
is an `ALC(Σ)` interpolant for `O' ⊨ C ⊑ ¬D`. -/
theorem example2_repaired_interpolant {k : ℕ} :
    IsALCInterpolantALCH.{u} (example2RepairedOntology k)
      (example2C k) (.neg (example2D k)) (example2Sig k) (example2E k) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine Concept.isALC_bigOr fun F hF => ?_
    rcases List.mem_map.mp hF with ⟨i, _, rfl⟩
    simp
  · refine Concept.inSignature_bigOr fun F hF => ?_
    rcases List.mem_map.mp hF with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact Concept.inSignature_existsRole_iff.mpr
      ⟨⟨i, hi, rfl⟩, (Concept.inSignature_atom _).mpr ⟨i, hi, rfl⟩⟩
  · rw [entailsALCH_iff]
    intro I hI d hd
    rw [example2C, Concept.eval_and] at hd
    rcases hd with ⟨hEx, hAll⟩
    rw [Concept.mem_eval_existsRole] at hEx
    rw [Concept.mem_eval_forallRole] at hAll
    rcases hEx with ⟨e, hre, hBe⟩
    have hOr := (Concept.mem_eval_imp.mp (hAll e hre)) hBe
    rw [Concept.mem_eval_bigOr] at hOr
    rcases hOr with ⟨F, hF, heF⟩
    rcases List.mem_map.mp hF with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hri : ⟨ex2RoleR, ex2RoleS' i⟩ ∈ (example2RepairedOntology k).ris := by
      simp only [example2RepairedOntology, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inl ⟨i, hi, rfl⟩
    have hs'e : I.interpR (ex2RoleS' i) d e :=
      (Interpretation.satisfiesRI_iff.mp (hI.ris _ hri)) d e hre
    rw [example2E, Concept.mem_eval_bigOr]
    refine ⟨.existsRole (ex2RoleS' i) (.atom (ex2ConceptA i)),
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
    rw [Concept.mem_eval_existsRole]
    exact ⟨e, hs'e, heF⟩
  · rw [entailsALCH_iff]
    intro I hI d hE
    rw [Concept.eval_neg]
    intro hD
    rw [example2E, Concept.mem_eval_bigOr] at hE
    rcases hE with ⟨F, hF, hdF⟩
    rcases List.mem_map.mp hF with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rw [Concept.mem_eval_existsRole] at hdF
    rcases hdF with ⟨e, hs'e, hAe⟩
    have hri : ⟨ex2RoleS' i, ex2RoleS i⟩ ∈ (example2RepairedOntology k).ris := by
      simp only [example2RepairedOntology, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨i, hi, rfl⟩
    have hse : I.interpR (ex2RoleS i) d e :=
      (Interpretation.satisfiesRI_iff.mp (hI.ris _ hri)) d e hs'e
    rw [example2D, Concept.mem_eval_bigAnd] at hD
    have hForall := hD (.forallRole (ex2RoleS i) (.neg (.atom (ex2ConceptA i))))
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    rw [Concept.mem_eval_forallRole] at hForall
    have hnotA := hForall e hse
    rw [Concept.eval_neg, Set.mem_compl_iff] at hnotA
    exact hnotA hAe

/-- Under the repaired ontology `O'`, `C` and `D` are not jointly `Σ`-bisimilarly consistent. -/
theorem example2_repaired_not_jointly_consistent {k : ℕ} :
    ¬ JointlyBisimConsistentALCH.{u} (example2RepairedOntology k)
      (example2C k) (example2D k) (example2Sig k) := by
  have hnot := not_jointlyBisimConsistentALCH_of_interpolant
    (example2_repaired_interpolant.{u} (k := k))
  rw [jointlyBisimConsistentALCH_iff] at hnot ⊢
  rintro ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC, hD, hB⟩
  exact hnot ⟨I₁, I₂, d₁, d₂, hI₁, hI₂, hC, by simpa using hD, hB⟩

/-- For `k ≥ 2`, no concept of shape `∃s'_i. F` for a single `i < k` can serve as an interpolant
for `O' ⊨ C ⊑ ¬D`, confirming the failure of single-role interpolant shapes (`main.tex:307`). -/
theorem example2_repaired_no_single_exists_interpolant {k : ℕ} (hk : 2 ≤ k)
    (i : ℕ) (hi : i < k) (F : Concept ℕ ℕ) :
    ¬ IsALCInterpolantALCH.{u} (example2RepairedOntology k)
      (example2C k) (.neg (example2D k)) (example2Sig k) (.existsRole (ex2RoleS' i) F) := by
  intro hInt
  let j : ℕ := if i = 0 then 1 else 0
  have hj : j < k := by dsimp [j]; split_ifs <;> omega
  have hji : j ≠ i := by dsimp [j]; split_ifs <;> omega
  let J₀ : Interpretation.{0} ℕ ℕ :=
    { Domain := Bool
      nonempty := ⟨false⟩
      interpC := fun A => {b | b = true ∧ (A = ex2ConceptB ∨ A = ex2ConceptA j)}
      interpR := fun r x y =>
        x = false ∧ y = true ∧
          (r = ex2RoleR ∨ (∃ t < k, r = ex2RoleS' t) ∨ (∃ t < k, r = ex2RoleS t)) }
  have hJ₀ : J₀.ModelsALCH (example2RepairedOntology k) := by
    refine ⟨by simp [example2RepairedOntology], fun ri hri => ?_⟩
    rw [Interpretation.satisfiesRI_iff]
    intro x y hxy
    simp only [example2RepairedOntology, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hri
    rcases hri with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨hxy.1, hxy.2.1, Or.inr (Or.inl ⟨t, ht, rfl⟩)⟩
    · exact ⟨hxy.1, hxy.2.1, Or.inr (Or.inr ⟨t, ht, rfl⟩)⟩
  have hC : (false : J₀.Domain) ∈ (example2C k).eval J₀ := by
    rw [example2C, Concept.eval_and]
    refine ⟨?_, ?_⟩
    · rw [Concept.mem_eval_existsRole]
      refine ⟨true, ⟨rfl, rfl, Or.inl rfl⟩, ?_⟩
      rw [Concept.eval_atom]
      exact ⟨rfl, Or.inl rfl⟩
    · rw [Concept.mem_eval_forallRole]
      intro e he
      rw [Concept.mem_eval_imp]
      intro _
      rw [Concept.mem_eval_bigOr]
      refine ⟨.atom (ex2ConceptA j), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
      rw [Concept.eval_atom]
      exact ⟨he.2.1, Or.inr rfl⟩
  have hEx := (entailsALCH_iff.mp hInt.entails_left) (Interpretation.ulift.{0, u} J₀)
    (Interpretation.modelsALCH_ulift hJ₀) (Interpretation.uliftPt.{0, u} J₀ false)
    ((Interpretation.mem_eval_uliftPt J₀ (example2C k) false).mpr hC)
  have hEx₀ := (Interpretation.mem_eval_uliftPt J₀ (.existsRole (ex2RoleS' i) F) false).mp hEx
  rw [Concept.mem_eval_existsRole] at hEx₀
  rcases hEx₀ with ⟨e, he, hFe⟩
  have he_true : e = true := he.2.1
  subst he_true
  let K₀ : Interpretation.{0} ℕ ℕ :=
    { Domain := Bool
      nonempty := ⟨false⟩
      interpC := J₀.interpC
      interpR := fun r x y =>
        x = false ∧ y = true ∧ (r = ex2RoleS' i ∨ r = ex2RoleS i) }
  have hK₀ : K₀.ModelsALCH (example2RepairedOntology k) := by
    refine ⟨by simp [example2RepairedOntology], fun ri hri => ?_⟩
    rw [Interpretation.satisfiesRI_iff]
    intro x y hxy
    simp only [example2RepairedOntology, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hri
    rcases hri with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · rcases hxy.2.2 with h | h
      · simp [ex2RoleR, ex2RoleS'] at h
      · simp [ex2RoleR, ex2RoleS] at h
    · rcases hxy.2.2 with h | h
      · have hti : t = i := by simp only [ex2RoleS'] at h; omega
        subst hti
        exact ⟨hxy.1, hxy.2.1, Or.inr rfl⟩
      · simp only [ex2RoleS', ex2RoleS] at h; omega
  have hBisim : Bisimilar (example2Sig k) J₀ true K₀ true := by
    rw [bisimilar_iff]
    refine ⟨fun x y => x = true ∧ y = true, ⟨?_, ?_, ?_⟩, ⟨rfl, rfl⟩⟩
    · intro x y ⟨hx, hy⟩ A _
      subst hx; subst hy; rfl
    · intro x y ⟨hx, _⟩ r _ x' hx'
      subst hx; cases hx'.1
    · intro x y ⟨_, hy⟩ r _ y' hy'
      subst hy; cases hy'.1
  have hF_ALC : F.IsALC := Concept.isALC_existsRole.mp hInt.isALCSig.isALC
  have hF_Sig : F.InSignature (example2Sig k) :=
    (Concept.inSignature_existsRole_iff.mp hInt.isALCSig.inSignature).2
  have hFK : (true : K₀.Domain) ∈ F.eval K₀ := (hBisim.eval_iff hF_ALC hF_Sig).mp hFe
  have hExK : (false : K₀.Domain) ∈ (Concept.existsRole (ex2RoleS' i) F).eval K₀ := by
    rw [Concept.mem_eval_existsRole]
    exact ⟨true, ⟨rfl, rfl, Or.inl rfl⟩, hFK⟩
  have hnDK := (entailsALCH_iff.mp hInt.entails_right) (Interpretation.ulift.{0, u} K₀)
    (Interpretation.modelsALCH_ulift hK₀) (Interpretation.uliftPt.{0, u} K₀ false)
    ((Interpretation.mem_eval_uliftPt K₀ (.existsRole (ex2RoleS' i) F) false).mpr hExK)
  have hDK : (false : K₀.Domain) ∈ (example2D k).eval K₀ := by
    rw [example2D, Concept.mem_eval_bigAnd]
    intro E hE
    rcases List.mem_map.mp hE with ⟨t, _, rfl⟩
    rw [Concept.mem_eval_forallRole]
    intro y hy
    rw [Concept.eval_neg, Set.mem_compl_iff, Concept.eval_atom]
    intro hAt
    rcases hy.2.2 with h | h
    · simp only [ex2RoleS, ex2RoleS'] at h; omega
    · have hti : t = i := by simp only [ex2RoleS] at h; omega
      subst hti
      rcases hAt.2 with hB | hA
      · simp [ex2ConceptA, ex2ConceptB] at hB
      · simp only [ex2ConceptA] at hA
        exact hji (by omega)
  rw [Concept.eval_neg, Set.mem_compl_iff] at hnDK
  exact hnDK ((Interpretation.mem_eval_uliftPt K₀ (example2D k) false).mpr hDK)

/-! ### Tower-Sized Family of Pairwise Distinguishable Trees -/

/-- Inductively constructed finite types representing `{s, s'}`-trees of depth `k`. -/
private def TreeType : ℕ → Type
  | 0 => Unit
  | k + 1 => (TreeType k → Bool) × (TreeType k → Bool)

private theorem treeType_card_exists :
    ∀ k : ℕ, ∃ (_ : Fintype (TreeType k)) (_ : DecidableEq (TreeType k)),
      tower k ≤ @Fintype.card (TreeType k) ‹_›
  | 0 => ⟨inferInstanceAs (Fintype Unit), inferInstanceAs (DecidableEq Unit), by
      rw [tower_zero]; exact le_rfl⟩
  | k + 1 => by
    obtain ⟨hFin, hDec, hCard⟩ := treeType_card_exists k
    let _ := hFin
    let _ := hDec
    refine ⟨inferInstanceAs (Fintype ((TreeType k → Bool) × (TreeType k → Bool))),
      inferInstanceAs (DecidableEq ((TreeType k → Bool) × (TreeType k → Bool))), ?_⟩
    rw [tower_succ]
    change 2 ^ tower k ≤ Fintype.card ((TreeType k → Bool) × (TreeType k → Bool))
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
    have hpow : 2 ^ tower k ≤ 2 ^ Fintype.card (TreeType k) :=
      Nat.pow_le_pow_right (by decide) hCard
    exact hpow.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

private def lbRoleR : ℕ := 0
private def lbRoleS : ℕ := 1
private def lbRoleS' : ℕ := 2

private def lbSigSS' : Signature ℕ ℕ where
  concepts := ∅
  roles := {lbRoleS, lbRoleS'}

/-- Disjoint union of all finite `{s, s'}`-trees of all depths `k : ℕ`. -/
private def allTreesModel : Interpretation.{0} ℕ ℕ where
  Domain := Sigma TreeType
  nonempty := ⟨⟨0, ()⟩⟩
  interpC _ := ∅
  interpR r x y :=
    (r = lbRoleS ∧ ∃ h : x.1 = y.1 + 1, (h ▸ x.2 : TreeType (y.1 + 1)).1 y.2 = true) ∨
    (r = lbRoleS' ∧ ∃ h : x.1 = y.1 + 1, (h ▸ x.2 : TreeType (y.1 + 1)).2 y.2 = true)

private def allTreesMk (k : ℕ) (t : TreeType k) : allTreesModel.Domain := ⟨k, t⟩

private theorem allTreesModel_s_iff (k : ℕ) (fs fs' : TreeType k → Bool)
    (y : allTreesModel.Domain) :
    allTreesModel.interpR lbRoleS (allTreesMk (k + 1) (fs, fs')) y ↔
      ∃ t : TreeType k, y = allTreesMk k t ∧ fs t = true := by
  constructor
  · rintro (⟨_, hEq, hval⟩ | ⟨hEq, _⟩)
    · rcases y with ⟨ky, ty⟩
      have hky : k = ky := Nat.succ.inj hEq
      subst hky
      exact ⟨ty, rfl, hval⟩
    · simp [lbRoleS, lbRoleS'] at hEq
  · rintro ⟨t, rfl, ht⟩
    exact Or.inl ⟨rfl, rfl, ht⟩

private theorem allTreesModel_s'_iff (k : ℕ) (fs fs' : TreeType k → Bool)
    (y : allTreesModel.Domain) :
    allTreesModel.interpR lbRoleS' (allTreesMk (k + 1) (fs, fs')) y ↔
      ∃ t : TreeType k, y = allTreesMk k t ∧ fs' t = true := by
  constructor
  · rintro (⟨hEq, _⟩ | ⟨_, hEq, hval⟩)
    · simp [lbRoleS, lbRoleS'] at hEq
    · rcases y with ⟨ky, ty⟩
      have hky : k = ky := Nat.succ.inj hEq
      subst hky
      exact ⟨ty, rfl, hval⟩
  · rintro ⟨t, rfl, ht⟩
    exact Or.inr ⟨rfl, rfl, ht⟩

private theorem allTreesModel_distinguish :
    ∀ (k : ℕ) (t₁ t₂ : TreeType k), t₁ ≠ t₂ →
      ∃ D : Concept ℕ ℕ, D.IsALCSig lbSigSS' ∧ D.roleDepth ≤ k ∧
        allTreesMk k t₁ ∈ D.eval allTreesModel ∧
        allTreesMk k t₂ ∉ D.eval allTreesModel
  | 0, (), (), hne => False.elim (hne rfl)
  | k + 1, (fs₁, fs₁'), (fs₂, fs₂'), hne => by
    classical
    obtain ⟨hFin, _, _⟩ := treeType_card_exists k
    let _ := hFin
    have hstep :
        ∀ (r : ℕ) (hr : r ∈ lbSigSS'.roles)
          (g₁ g₂ : TreeType k → Bool) (x₁ x₂ : allTreesModel.Domain),
          (∀ y, allTreesModel.interpR r x₁ y ↔ ∃ t : TreeType k, y = allTreesMk k t ∧ g₁ t = true) →
          (∀ y, allTreesModel.interpR r x₂ y ↔ ∃ t : TreeType k, y = allTreesMk k t ∧ g₂ t = true) →
          (∃ u : TreeType k, g₁ u = true ∧ g₂ u = false) →
          ∃ D : Concept ℕ ℕ, D.IsALCSig lbSigSS' ∧ D.roleDepth ≤ k + 1 ∧
            x₁ ∈ D.eval allTreesModel ∧ x₂ ∉ D.eval allTreesModel := by
      intro r hr g₁ g₂ x₁ x₂ hx₁ hx₂ ⟨u, hu₁, hu₂⟩
      let others : List (TreeType k) := (Finset.univ.filter (fun v => g₂ v = true)).toList
      have hchoose : ∀ v ∈ others, ∃ Dv : Concept ℕ ℕ, Dv.IsALCSig lbSigSS' ∧ Dv.roleDepth ≤ k ∧
          allTreesMk k u ∈ Dv.eval allTreesModel ∧
          allTreesMk k v ∉ Dv.eval allTreesModel := by
        intro v hv
        have hv2 : g₂ v = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
        have huv : u ≠ v := fun h => by rw [h, hv2] at hu₂; exact Bool.noConfusion hu₂
        exact allTreesModel_distinguish k u v huv
      let Dfn : TreeType k → Concept ℕ ℕ := fun v =>
        if hv : v ∈ others then Classical.choose (hchoose v hv) else .top
      let phi : Concept ℕ ℕ := .bigAnd (others.map Dfn)
      refine ⟨.existsRole r phi, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [Concept.isALC_existsRole]
        refine Concept.isALC_bigAnd fun E hE => ?_
        rcases List.mem_map.mp hE with ⟨v, hv, rfl⟩
        dsimp only [Dfn]
        split_ifs
        exact (Classical.choose_spec (hchoose v hv)).1.isALC
      · rw [Concept.inSignature_existsRole_iff]
        refine ⟨hr, Concept.inSignature_bigAnd fun E hE => ?_⟩
        rcases List.mem_map.mp hE with ⟨v, hv, rfl⟩
        dsimp only [Dfn]
        split_ifs
        exact (Classical.choose_spec (hchoose v hv)).1.inSignature
      · rw [Concept.roleDepth_existsRole]
        refine Nat.succ_le_succ (Concept.roleDepth_bigAnd_le fun E hE => ?_)
        rcases List.mem_map.mp hE with ⟨v, hv, rfl⟩
        dsimp only [Dfn]
        split_ifs
        exact (Classical.choose_spec (hchoose v hv)).2.1
      · rw [Concept.mem_eval_existsRole]
        refine ⟨allTreesMk k u, (hx₁ _).mpr ⟨u, rfl, hu₁⟩, ?_⟩
        rw [Concept.mem_eval_bigAnd]
        intro E hE
        rcases List.mem_map.mp hE with ⟨v, hv, rfl⟩
        dsimp only [Dfn]
        split_ifs
        exact (Classical.choose_spec (hchoose v hv)).2.2.1
      · rw [Concept.mem_eval_existsRole]
        rintro ⟨y, hy, hphi⟩
        rcases (hx₂ y).mp hy with ⟨v, rfl, hv2⟩
        have hv : v ∈ others :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩)
        rw [Concept.mem_eval_bigAnd] at hphi
        have hDv := hphi (Dfn v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
        dsimp only [Dfn] at hDv
        split_ifs at hDv
        exact (Classical.choose_spec (hchoose v hv)).2.2.2 hDv
    have hdiff : fs₁ ≠ fs₂ ∨ fs₁' ≠ fs₂' := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases hdiff with hfs | hfs'
    · have hex : ∃ u : TreeType k, fs₁ u ≠ fs₂ u := by
        by_contra hall; push Not at hall; exact hfs (funext hall)
      rcases hex with ⟨u, hu⟩
      cases h1 : fs₁ u <;> cases h2 : fs₂ u
      · rw [h1, h2] at hu; exact False.elim (hu rfl)
      · obtain ⟨D, hSig, hDep, hIn2, hOut1⟩ :=
          hstep lbRoleS (by simp [lbSigSS']) fs₂ fs₁
            (allTreesMk (k + 1) (fs₂, fs₂')) (allTreesMk (k + 1) (fs₁, fs₁'))
            (allTreesModel_s_iff k fs₂ fs₂') (allTreesModel_s_iff k fs₁ fs₁') ⟨u, h2, h1⟩
        exact ⟨.neg D, ⟨Concept.isALC_neg.mpr hSig.isALC,
          Concept.inSignature_neg.mpr hSig.inSignature⟩,
          by simpa using hDep, by simpa using hOut1, by simpa using hIn2⟩
      · exact hstep lbRoleS (by simp [lbSigSS']) fs₁ fs₂
          (allTreesMk (k + 1) (fs₁, fs₁')) (allTreesMk (k + 1) (fs₂, fs₂'))
          (allTreesModel_s_iff k fs₁ fs₁') (allTreesModel_s_iff k fs₂ fs₂') ⟨u, h1, h2⟩
      · rw [h1, h2] at hu; exact False.elim (hu rfl)
    · have hex : ∃ u : TreeType k, fs₁' u ≠ fs₂' u := by
        by_contra hall; push Not at hall; exact hfs' (funext hall)
      rcases hex with ⟨u, hu⟩
      cases h1 : fs₁' u <;> cases h2 : fs₂' u
      · rw [h1, h2] at hu; exact False.elim (hu rfl)
      · obtain ⟨D, hSig, hDep, hIn2, hOut1⟩ :=
          hstep lbRoleS' (by simp [lbSigSS']) fs₂' fs₁'
            (allTreesMk (k + 1) (fs₂, fs₂')) (allTreesMk (k + 1) (fs₁, fs₁'))
            (allTreesModel_s'_iff k fs₂ fs₂') (allTreesModel_s'_iff k fs₁ fs₁') ⟨u, h2, h1⟩
        exact ⟨.neg D, ⟨Concept.isALC_neg.mpr hSig.isALC,
          Concept.inSignature_neg.mpr hSig.inSignature⟩,
          by simpa using hDep, by simpa using hOut1, by simpa using hIn2⟩
      · exact hstep lbRoleS' (by simp [lbSigSS']) fs₁' fs₂'
          (allTreesMk (k + 1) (fs₁, fs₁')) (allTreesMk (k + 1) (fs₂, fs₂'))
          (allTreesModel_s'_iff k fs₁ fs₁') (allTreesModel_s'_iff k fs₂ fs₂') ⟨u, h1, h2⟩
      · rw [h1, h2] at hu; exact False.elim (hu rfl)

private theorem pigeonhole_treeType (k : ℕ) (U : Concept ℕ ℕ) (hsmall : U.astSize < tower k) :
    ∃ t₁ t₂ : TreeType (k + 1), t₁ ≠ t₂ ∧
      ∀ E ∈ U.rawSubconcepts,
        allTreesMk (k + 1) t₁ ∈ E.eval allTreesModel ↔
          allTreesMk (k + 1) t₂ ∈ E.eval allTreesModel := by
  classical
  obtain ⟨hFin, _, hCard⟩ := treeType_card_exists (k + 1)
  let _ := hFin
  let f : TreeType (k + 1) → (U.rawSubconcepts → Bool) :=
    fun t E => decide (allTreesMk (k + 1) t ∈ E.1.eval allTreesModel)
  have hcard : Fintype.card (U.rawSubconcepts → Bool) < Fintype.card (TreeType (k + 1)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hlt : U.rawSubconcepts.card < tower k :=
      (Concept.card_rawSubconcepts_le_astSize U).trans_lt hsmall
    calc 2 ^ U.rawSubconcepts.card
        < 2 ^ tower k := Nat.pow_lt_pow_right (by decide) hlt
      _ = tower (k + 1) := (tower_succ k).symm
      _ ≤ Fintype.card (TreeType (k + 1)) := hCard
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨t₁, t₂, hne, fun E hE => ?_⟩
  have hfe := congrFun heq ⟨E, hE⟩
  simpa [f] using hfe

/-! ### Theorem 3 (`thm:uniform`, `main.tex:324--340`) -/

/-- Witness ontology `O = {r ⊑ s, r ⊑ s'}` for Theorem 3 (`thm:uniform`). -/
def thmUniformOntology : ALCHOntology ℕ ℕ where
  cis := ∅
  ris := {⟨lbRoleR, lbRoleS⟩, ⟨lbRoleR, lbRoleS'⟩}
  cis_isALC := by simp

/-- Witness concept `C₀ = ∃r.⊤` for Theorem 3 (`thm:uniform`). -/
def thmUniformConcept : Concept ℕ ℕ := .existsRole lbRoleR .top

/-- Witness signature `Σ = {s, s'}` for Theorem 3 (`thm:uniform`). -/
def thmUniformSig : Signature ℕ ℕ := lbSigSS'

private def thmUniformModel (k : ℕ) (t₁ t₂ : TreeType k) : Interpretation.{0} ℕ ℕ where
  Domain := Option (Option (Sigma TreeType))
  nonempty := ⟨none⟩
  interpC _ := ∅
  interpR r x y :=
    match x, y with
    | none, some (some z) =>
      z = ⟨k, t₁⟩ ∧ (r = lbRoleR ∨ r = lbRoleS ∨ r = lbRoleS')
    | some none, some (some z) =>
      (r = lbRoleS ∧ z = ⟨k, t₁⟩) ∨ (r = lbRoleS' ∧ z = ⟨k, t₂⟩)
    | some (some x'), some (some y') => allTreesModel.interpR r x' y'
    | _, _ => False

private def thmUniformE1 (k : ℕ) (t₁ t₂ : TreeType k) : (thmUniformModel k t₁ t₂).Domain := none
private def thmUniformE2 (k : ℕ) (t₁ t₂ : TreeType k) :
    (thmUniformModel k t₁ t₂).Domain := some none
private noncomputable def thmUniformEmb (k : ℕ) (t₁ t₂ : TreeType k) (x : allTreesModel.Domain) :
    (thmUniformModel k t₁ t₂).Domain := some (some x)

private theorem thmUniformModel_embed (k : ℕ) (t₁ t₂ : TreeType k)
    (C : Concept ℕ ℕ) (x : allTreesModel.Domain) :
    thmUniformEmb k t₁ t₂ x ∈ C.eval (thmUniformModel k t₁ t₂) ↔
      x ∈ C.eval allTreesModel := by
  induction C generalizing x with
  | top => simp
  | atom A =>
    simp only [Concept.eval_atom, thmUniformModel, allTreesModel]
    exact ⟨False.elim, False.elim⟩
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    simp only [Concept.mem_eval_atLeast]
    let emb : {e : allTreesModel.Domain // allTreesModel.interpR r x e ∧ e ∈ C.eval allTreesModel} →
        {y : (thmUniformModel k t₁ t₂).Domain //
          (thmUniformModel k t₁ t₂).interpR r (thmUniformEmb k t₁ t₂ x) y ∧
            y ∈ C.eval (thmUniformModel k t₁ t₂)} :=
      fun ⟨e, hr, hC⟩ => ⟨thmUniformEmb k t₁ t₂ e, hr, (ih e).mpr hC⟩
    have hbij : Function.Bijective emb := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h => ?_, fun ⟨y, hr, hC⟩ => ?_⟩
      · have hy := congrArg Subtype.val h
        exact Subtype.ext (Option.some.inj (Option.some.inj hy))
      · rcases y with _ | _ | e
        · exact False.elim hr
        · exact False.elim hr
        · exact ⟨⟨e, hr, (ih e).mp hC⟩, rfl⟩
    rw [(ENat.card_congr (Equiv.ofBijective emb hbij)).symm]

/-- **Theorem 3 (`thm:uniform`, `main.tex:324--340`)**: There is an ALCH ontology `O`, an ALC
concept `C₀`, and a signature `Σ` such that for every `n`, no `(Σ, n)`-uniform interpolant of
`C₀` under `O` has size smaller than `Tower(n - 2)`. -/
theorem thm_uniform :
    ∃ (O : ALCHOntology ℕ ℕ) (C₀ : Concept ℕ ℕ) (sig : Signature ℕ ℕ),
      C₀.IsALC ∧
      ∀ (n : ℕ) (U : Concept ℕ ℕ),
        IsUniformInterpolantALCH.{u} O C₀ sig n U →
          tower (n - 2) ≤ U.astSize ∧ tower (n - 2) ≤ U.wordSize := by
  refine ⟨thmUniformOntology, thmUniformConcept, thmUniformSig, by simp [thmUniformConcept],
    fun n U hU => ?_⟩
  suffices hAst : tower (n - 2) ≤ U.astSize from ⟨hAst, hAst.trans U.astSize_le_wordSize⟩
  by_cases hn : n < 2
  · have hsub : n - 2 = 0 := by omega
    rw [hsub, tower_zero]
    exact U.astSize_pos
  · push Not at hn
    by_contra hlt
    push Not at hlt
    obtain ⟨t₁, t₂, hne, hagree⟩ := pigeonhole_treeType (n - 2) U hlt
    obtain ⟨D, hDSig, hDDepth, hD₁, hD₂⟩ := allTreesModel_distinguish ((n - 2) + 1) t₁ t₂ hne
    let J₀ := thmUniformModel ((n - 2) + 1) t₁ t₂
    have hJ₀ : J₀.ModelsALCH thmUniformOntology := by
      refine ⟨by simp [thmUniformOntology], fun ri hri => ?_⟩
      rw [Interpretation.satisfiesRI_iff]
      intro x y hxy
      simp only [thmUniformOntology, Finset.mem_insert, Finset.mem_singleton] at hri
      rcases hri with rfl | rfl
      · rcases x with _ | _ | x' <;> rcases y with _ | _ | y' <;> try exact False.elim hxy
        · exact ⟨hxy.1, Or.inr (Or.inl rfl)⟩
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [lbRoleR, lbRoleS, lbRoleS'] at h
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [lbRoleR, lbRoleS, lbRoleS'] at h
      · rcases x with _ | _ | x' <;> rcases y with _ | _ | y' <;> try exact False.elim hxy
        · exact ⟨hxy.1, Or.inr (Or.inr rfl)⟩
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [lbRoleR, lbRoleS, lbRoleS'] at h
        · rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [lbRoleR, lbRoleS, lbRoleS'] at h
    have hC₀ : thmUniformE1 ((n - 2) + 1) t₁ t₂ ∈ thmUniformConcept.eval J₀ := by
      rw [thmUniformConcept, Concept.mem_eval_existsRole]
      exact ⟨thmUniformEmb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩, ⟨rfl, Or.inl rfl⟩, by simp⟩
    have hU_e₁ : thmUniformE1 ((n - 2) + 1) t₁ t₂ ∈ U.eval J₀ := by
      have h := (entailsALCH_iff.mp hU.entails_left) (Interpretation.ulift.{0, u} J₀)
        (Interpretation.modelsALCH_ulift hJ₀)
        (Interpretation.uliftPt.{0, u} J₀ (thmUniformE1 _ t₁ t₂))
        ((Interpretation.mem_eval_uliftPt J₀ thmUniformConcept (thmUniformE1 _ t₁ t₂)).mpr hC₀)
      exact (Interpretation.mem_eval_uliftPt J₀ U (thmUniformE1 _ t₁ t₂)).mp h
    have he₁e₂ : ∀ E ∈ U.rawSubconcepts, E.IsALCSig thmUniformSig →
        (thmUniformE1 ((n - 2) + 1) t₁ t₂ ∈ E.eval J₀ ↔
          thmUniformE2 ((n - 2) + 1) t₁ t₂ ∈ E.eval J₀) := by
      intro E hE hESig
      induction E with
      | top => simp
      | atom A =>
        have hA := (Concept.inSignature_atom A).mp hESig.inSignature
        exact False.elim hA
      | neg E ih =>
        have hsub : E ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_neg E)
        have hESig' : E.IsALCSig thmUniformSig :=
          ⟨Concept.isALC_neg.mp hESig.isALC, Concept.inSignature_neg.mp hESig.inSignature⟩
        simp [ih hsub hESig']
      | and E F ihE ihF =>
        have hsubE : E ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_and_left E F)
        have hsubF : F ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_and_right E F)
        have hALC := Concept.isALC_and_iff.mp hESig.isALC
        have hSig := Concept.inSignature_and_iff.mp hESig.inSignature
        simp [ihE hsubE ⟨hALC.1, hSig.1⟩, ihF hsubF ⟨hALC.2, hSig.2⟩]
      | atLeast m r E _ =>
        obtain ⟨rfl, _⟩ := Concept.isALC_atLeast_iff.mp hESig.isALC
        obtain ⟨hr, _⟩ := Concept.inSignature_atLeast_iff.mp hESig.inSignature
        have hsubE : E ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_atLeast 1 r E)
        rw [Concept.atLeast_one_eq_existsRole, Concept.mem_eval_existsRole,
          Concept.mem_eval_existsRole]
        rcases hr with rfl | rfl
        · constructor
          · rintro ⟨y, hy, hEy⟩
            rcases y with _ | _ | z
            · exact False.elim hy
            · exact False.elim hy
            · rcases hy with ⟨rfl, _⟩
              exact ⟨thmUniformEmb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩, Or.inl ⟨rfl, rfl⟩, hEy⟩
          · rintro ⟨y, hy, hEy⟩
            rcases y with _ | _ | z
            · exact False.elim hy
            · exact False.elim hy
            · rcases hy with ⟨_, rfl⟩ | ⟨hEq, _⟩
              · exact ⟨thmUniformEmb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩,
                  ⟨rfl, Or.inr (Or.inl rfl)⟩, hEy⟩
              · simp [lbRoleS, lbRoleS'] at hEq
        · constructor
          · rintro ⟨y, hy, hEy⟩
            rcases y with _ | _ | z
            · exact False.elim hy
            · exact False.elim hy
            · rcases hy with ⟨rfl, _⟩
              have hEt₁ : (⟨(n - 2) + 1, t₁⟩ : allTreesModel.Domain) ∈ E.eval allTreesModel :=
                (thmUniformModel_embed _ t₁ t₂ E _).mp hEy
              have hEt₂ : (⟨(n - 2) + 1, t₂⟩ : allTreesModel.Domain) ∈ E.eval allTreesModel :=
                (hagree E hsubE).mp hEt₁
              exact ⟨thmUniformEmb _ t₁ t₂ ⟨(n - 2) + 1, t₂⟩, Or.inr ⟨rfl, rfl⟩,
                (thmUniformModel_embed _ t₁ t₂ E _).mpr hEt₂⟩
          · rintro ⟨y, hy, hEy⟩
            rcases y with _ | _ | z
            · exact False.elim hy
            · exact False.elim hy
            · rcases hy with ⟨hEq, _⟩ | ⟨_, rfl⟩
              · simp [lbRoleS, lbRoleS'] at hEq
              · have hEt₂ : (⟨(n - 2) + 1, t₂⟩ : allTreesModel.Domain) ∈ E.eval allTreesModel :=
                  (thmUniformModel_embed _ t₁ t₂ E _).mp hEy
                have hEt₁ : (⟨(n - 2) + 1, t₁⟩ : allTreesModel.Domain) ∈ E.eval allTreesModel :=
                  (hagree E hsubE).mpr hEt₂
                exact ⟨thmUniformEmb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩,
                  ⟨rfl, Or.inr (Or.inr rfl)⟩,
                  (thmUniformModel_embed _ t₁ t₂ E _).mpr hEt₁⟩
    have hU_e₂ : thmUniformE2 ((n - 2) + 1) t₁ t₂ ∈ U.eval J₀ :=
      (he₁e₂ U U.self_mem_rawSubconcepts hU.isALCSig).mp hU_e₁
    let target : Concept ℕ ℕ := .imp (.forallRole lbRoleS D) (.existsRole lbRoleS' D)
    have htargetSig : target.IsALCSig thmUniformSig := by
      refine ⟨Concept.isALC_imp_iff.mpr ⟨Concept.isALC_forallRole.mpr hDSig.isALC,
        Concept.isALC_existsRole.mpr hDSig.isALC⟩,
        Concept.inSignature_imp_iff.mpr
          ⟨Concept.inSignature_forallRole_iff.mpr
            ⟨by simp [thmUniformSig, lbSigSS'], hDSig.inSignature⟩,
           Concept.inSignature_existsRole_iff.mpr
            ⟨by simp [thmUniformSig, lbSigSS'], hDSig.inSignature⟩⟩⟩
    have htargetDepth : target.roleDepth ≤ n := by
      simp only [target, Concept.roleDepth_imp, Concept.roleDepth_forallRole,
        Concept.roleDepth_existsRole, max_self]
      omega
    have htargetEnt : EntailsALCH.{u} thmUniformOntology thmUniformConcept target := by
      rw [entailsALCH_iff]
      intro I hI d hd
      rw [Concept.mem_eval_imp]
      intro hAll
      rw [thmUniformConcept, Concept.mem_eval_existsRole] at hd
      rw [Concept.mem_eval_forallRole] at hAll
      rw [Concept.mem_eval_existsRole]
      rcases hd with ⟨e, hre, _⟩
      have hriS : ⟨lbRoleR, lbRoleS⟩ ∈ thmUniformOntology.ris := by simp [thmUniformOntology]
      have hriS' : ⟨lbRoleR, lbRoleS'⟩ ∈ thmUniformOntology.ris := by simp [thmUniformOntology]
      have hse : I.interpR lbRoleS d e :=
        (Interpretation.satisfiesRI_iff.mp (hI.ris _ hriS)) d e hre
      have hs'e : I.interpR lbRoleS' d e :=
        (Interpretation.satisfiesRI_iff.mp (hI.ris _ hriS')) d e hre
      exact ⟨e, hs'e, hAll e hse⟩
    have hU_target := hU.strongest target htargetSig htargetDepth htargetEnt
    have he₂_target := (Interpretation.mem_eval_uliftPt J₀ target (thmUniformE2 _ t₁ t₂)).mp
      ((entailsALCH_iff.mp hU_target) (Interpretation.ulift.{0, u} J₀)
        (Interpretation.modelsALCH_ulift hJ₀)
        (Interpretation.uliftPt.{0, u} J₀ (thmUniformE2 _ t₁ t₂))
        ((Interpretation.mem_eval_uliftPt J₀ U (thmUniformE2 _ t₁ t₂)).mpr hU_e₂))
    have he₂_all : thmUniformE2 ((n - 2) + 1) t₁ t₂ ∈ (Concept.forallRole lbRoleS D).eval J₀ := by
      rw [Concept.mem_eval_forallRole]
      intro y hy
      rcases y with _ | _ | z
      · exact False.elim hy
      · exact False.elim hy
      · rcases hy with ⟨_, rfl⟩ | ⟨hEq, _⟩
        · exact (thmUniformModel_embed _ t₁ t₂ D _).mpr hD₁
        · simp [lbRoleS, lbRoleS'] at hEq
    have he₂_ex := (Concept.mem_eval_imp.mp he₂_target) he₂_all
    rw [Concept.mem_eval_existsRole] at he₂_ex
    rcases he₂_ex with ⟨y, hy, hDy⟩
    rcases y with _ | _ | z
    · exact False.elim hy
    · exact False.elim hy
    · rcases hy with ⟨hEq, _⟩ | ⟨_, rfl⟩
      · simp [lbRoleS, lbRoleS'] at hEq
      · exact hD₂ ((thmUniformModel_embed _ t₁ t₂ D _).mp hDy)

/-! ### Theorem 7 (`thm:uniform2`, `main.tex:497--502`) -/

/-- Witness concept `C₀ = (≤ 1 r.⊤)` for Theorem 7 (`thm:uniform2`). -/
def thmUniform2Concept : Concept ℕ ℕ := .atMost 1 lbRoleR .top

/-- Witness signature `Σ = {r, s, s'}` for Theorem 7 (`thm:uniform2`). -/
def thmUniform2Sig : Signature ℕ ℕ where
  concepts := ∅
  roles := {lbRoleR, lbRoleS, lbRoleS'}

private def thmUniform2Model (k : ℕ) (t₁ t₂ : TreeType k) : Interpretation.{0} ℕ ℕ where
  Domain := Option (Option (Sigma TreeType))
  nonempty := ⟨none⟩
  interpC _ := ∅
  interpR r x y :=
    match x, y with
    | none, some (some z) => r = lbRoleR ∧ z = ⟨k, t₁⟩
    | some none, some (some z) => r = lbRoleR ∧ (z = ⟨k, t₁⟩ ∨ z = ⟨k, t₂⟩)
    | some (some x'), some (some y') => allTreesModel.interpR r x' y'
    | _, _ => False

private def thmUniform2E1 (k : ℕ) (t₁ t₂ : TreeType k) :
    (thmUniform2Model k t₁ t₂).Domain := none
private def thmUniform2E2 (k : ℕ) (t₁ t₂ : TreeType k) :
    (thmUniform2Model k t₁ t₂).Domain := some none
private noncomputable def thmUniform2Emb (k : ℕ) (t₁ t₂ : TreeType k) (x : allTreesModel.Domain) :
    (thmUniform2Model k t₁ t₂).Domain := some (some x)

private theorem thmUniform2Model_embed (k : ℕ) (t₁ t₂ : TreeType k)
    (C : Concept ℕ ℕ) (x : allTreesModel.Domain) :
    thmUniform2Emb k t₁ t₂ x ∈ C.eval (thmUniform2Model k t₁ t₂) ↔
      x ∈ C.eval allTreesModel := by
  induction C generalizing x with
  | top => simp
  | atom A =>
    simp only [Concept.eval_atom, thmUniform2Model, allTreesModel]
    exact ⟨False.elim, False.elim⟩
  | neg C ih => simp [ih]
  | and C D ihC ihD => simp [ihC, ihD]
  | atLeast n r C ih =>
    simp only [Concept.mem_eval_atLeast]
    let emb : {e : allTreesModel.Domain // allTreesModel.interpR r x e ∧ e ∈ C.eval allTreesModel} →
        {y : (thmUniform2Model k t₁ t₂).Domain //
          (thmUniform2Model k t₁ t₂).interpR r (thmUniform2Emb k t₁ t₂ x) y ∧
            y ∈ C.eval (thmUniform2Model k t₁ t₂)} :=
      fun ⟨e, hr, hC⟩ => ⟨thmUniform2Emb k t₁ t₂ e, hr, (ih e).mpr hC⟩
    have hbij : Function.Bijective emb := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ h => ?_, fun ⟨y, hr, hC⟩ => ?_⟩
      · have hy := congrArg Subtype.val h
        exact Subtype.ext (Option.some.inj (Option.some.inj hy))
      · rcases y with _ | _ | e
        · exact False.elim hr
        · exact False.elim hr
        · exact ⟨⟨e, hr, (ih e).mp hC⟩, rfl⟩
    rw [(ENat.card_congr (Equiv.ofBijective emb hbij)).symm]

/-- **Theorem 7 (`thm:uniform2`, `main.tex:497--502`)**: There is an ALCQ concept `C₀` and a
signature `Σ` such that for every `n`, no `(Σ, n)`-uniform ALC interpolant of `C₀` (under the
empty ALCQ ontology) has size smaller than `Tower(n - 2)`. -/
theorem thm_uniform2 :
    ∃ (C₀ : Concept ℕ ℕ) (sig : Signature ℕ ℕ),
      ∀ (n : ℕ) (U : Concept ℕ ℕ),
        IsUniformInterpolantALCQ.{u} ALCQOntology.empty C₀ sig n U →
          tower (n - 2) ≤ U.astSize ∧ tower (n - 2) ≤ U.wordSize := by
  refine ⟨thmUniform2Concept, thmUniform2Sig, fun n U hU => ?_⟩
  suffices hAst : tower (n - 2) ≤ U.astSize from ⟨hAst, hAst.trans U.astSize_le_wordSize⟩
  by_cases hn : n < 2
  · have hsub : n - 2 = 0 := by omega
    rw [hsub, tower_zero]
    exact U.astSize_pos
  · push Not at hn
    by_contra hlt
    push Not at hlt
    obtain ⟨t₁, t₂, hne, hagree⟩ := pigeonhole_treeType (n - 2) U hlt
    obtain ⟨D, hDSig, hDDepth, hD₁, hD₂⟩ := allTreesModel_distinguish ((n - 2) + 1) t₁ t₂ hne
    let J₀ := thmUniform2Model ((n - 2) + 1) t₁ t₂
    have hJ₀ : J₀.ModelsALCQ ALCQOntology.empty := ⟨by simp⟩
    have hC₀ : thmUniform2E1 ((n - 2) + 1) t₁ t₂ ∈ thmUniform2Concept.eval J₀ := by
      rw [thmUniform2Concept, Concept.mem_eval_atMost, Nat.cast_one]
      refine (ENat.card_le_one_iff_subsingleton _).mpr ⟨?_⟩
      rintro ⟨y₁, hy₁, _⟩ ⟨y₂, hy₂, _⟩
      rcases y₁ with _ | _ | z₁ <;> try exact False.elim hy₁
      rcases y₂ with _ | _ | z₂ <;> try exact False.elim hy₂
      have hz : z₁ = z₂ := hy₁.2.trans hy₂.2.symm
      exact Subtype.ext (congrArg (Option.some ∘ Option.some) hz)
    have hU_e₁ : thmUniform2E1 ((n - 2) + 1) t₁ t₂ ∈ U.eval J₀ := by
      have h := (entailsALCQ_iff.mp hU.entails_left) (Interpretation.ulift.{0, u} J₀)
        (Interpretation.modelsALCQ_ulift hJ₀)
        (Interpretation.uliftPt.{0, u} J₀ (thmUniform2E1 _ t₁ t₂))
        ((Interpretation.mem_eval_uliftPt J₀ thmUniform2Concept (thmUniform2E1 _ t₁ t₂)).mpr hC₀)
      exact (Interpretation.mem_eval_uliftPt J₀ U (thmUniform2E1 _ t₁ t₂)).mp h
    have he₁e₂ : ∀ E ∈ U.rawSubconcepts, E.IsALCSig thmUniform2Sig →
        (thmUniform2E1 ((n - 2) + 1) t₁ t₂ ∈ E.eval J₀ ↔
          thmUniform2E2 ((n - 2) + 1) t₁ t₂ ∈ E.eval J₀) := by
      intro E hE hESig
      induction E with
      | top => simp
      | atom A =>
        have hA := (Concept.inSignature_atom A).mp hESig.inSignature
        exact False.elim hA
      | neg E ih =>
        have hsub : E ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_neg E)
        have hESig' : E.IsALCSig thmUniform2Sig :=
          ⟨Concept.isALC_neg.mp hESig.isALC, Concept.inSignature_neg.mp hESig.inSignature⟩
        simp [ih hsub hESig']
      | and E F ihE ihF =>
        have hsubE : E ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_and_left E F)
        have hsubF : F ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_and_right E F)
        have hALC := Concept.isALC_and_iff.mp hESig.isALC
        have hSig := Concept.inSignature_and_iff.mp hESig.inSignature
        simp [ihE hsubE ⟨hALC.1, hSig.1⟩, ihF hsubF ⟨hALC.2, hSig.2⟩]
      | atLeast m r E _ =>
        obtain ⟨rfl, _⟩ := Concept.isALC_atLeast_iff.mp hESig.isALC
        obtain ⟨hr, _⟩ := Concept.inSignature_atLeast_iff.mp hESig.inSignature
        have hsubE : E ∈ U.rawSubconcepts :=
          Concept.rawSubconcepts_sub hE (Concept.mem_rawSubconcepts_atLeast 1 r E)
        rw [Concept.atLeast_one_eq_existsRole, Concept.mem_eval_existsRole,
          Concept.mem_eval_existsRole]
        rcases hr with rfl | rfl | rfl
        · constructor
          · rintro ⟨y, hy, hEy⟩
            rcases y with _ | _ | z
            · exact False.elim hy
            · exact False.elim hy
            · rcases hy with ⟨_, rfl⟩
              exact ⟨thmUniform2Emb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩, ⟨rfl, Or.inl rfl⟩, hEy⟩
          · rintro ⟨y, hy, hEy⟩
            rcases y with _ | _ | z
            · exact False.elim hy
            · exact False.elim hy
            · rcases hy with ⟨_, rfl | rfl⟩
              · exact ⟨thmUniform2Emb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩, ⟨rfl, rfl⟩, hEy⟩
              · have hEt₂ := (thmUniform2Model_embed _ t₁ t₂ E _).mp hEy
                have hEt₁ := (hagree E hsubE).mpr hEt₂
                exact ⟨thmUniform2Emb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩, ⟨rfl, rfl⟩,
                  (thmUniform2Model_embed _ t₁ t₂ E _).mpr hEt₁⟩
        · constructor
          · rintro ⟨y, hy, _⟩
            rcases y with _ | _ | z <;> try exact False.elim hy
            simp [J₀, thmUniform2Model, thmUniform2E1, lbRoleS, lbRoleR] at hy
          · rintro ⟨y, hy, _⟩
            rcases y with _ | _ | z <;> try exact False.elim hy
            simp [J₀, thmUniform2Model, thmUniform2E2, lbRoleS, lbRoleR] at hy
        · constructor
          · rintro ⟨y, hy, _⟩
            rcases y with _ | _ | z <;> try exact False.elim hy
            simp [J₀, thmUniform2Model, thmUniform2E1, lbRoleS', lbRoleR] at hy
          · rintro ⟨y, hy, _⟩
            rcases y with _ | _ | z <;> try exact False.elim hy
            simp [J₀, thmUniform2Model, thmUniform2E2, lbRoleS', lbRoleR] at hy
    have hU_e₂ : thmUniform2E2 ((n - 2) + 1) t₁ t₂ ∈ U.eval J₀ :=
      (he₁e₂ U U.self_mem_rawSubconcepts hU.isALCSig).mp hU_e₁
    have hDSig2 : D.InSignature thmUniform2Sig :=
      Concept.inSignature_mono (sig₁ := lbSigSS') (sig₂ := thmUniform2Sig)
        (fun _ hc => hc) (fun r hr => Or.inr hr) hDSig.inSignature
    let target : Concept ℕ ℕ := .imp (.existsRole lbRoleR D) (.forallRole lbRoleR D)
    have htargetSig : target.IsALCSig thmUniform2Sig := by
      refine ⟨Concept.isALC_imp_iff.mpr ⟨Concept.isALC_existsRole.mpr hDSig.isALC,
        Concept.isALC_forallRole.mpr hDSig.isALC⟩,
        Concept.inSignature_imp_iff.mpr
          ⟨Concept.inSignature_existsRole_iff.mpr ⟨by simp [thmUniform2Sig], hDSig2⟩,
           Concept.inSignature_forallRole_iff.mpr ⟨by simp [thmUniform2Sig], hDSig2⟩⟩⟩
    have htargetDepth : target.roleDepth ≤ n := by
      simp only [target, Concept.roleDepth_imp, Concept.roleDepth_existsRole,
        Concept.roleDepth_forallRole, max_self]
      omega
    have htargetEnt : EntailsALCQ.{u} ALCQOntology.empty thmUniform2Concept target := by
      rw [entailsALCQ_iff]
      intro I _ d hd
      rw [Concept.mem_eval_imp]
      intro hEx
      rw [thmUniform2Concept, Concept.mem_eval_atMost, Nat.cast_one] at hd
      rw [Concept.mem_eval_existsRole] at hEx
      rw [Concept.mem_eval_forallRole]
      rcases hEx with ⟨e₁, hre₁, hDe₁⟩
      intro e₂ hre₂
      have hsub := (ENat.card_le_one_iff_subsingleton _).mp hd
      have heq : (⟨e₁, hre₁, by simp⟩ :
          {e : I.Domain // I.interpR lbRoleR d e ∧ e ∈ Concept.top.eval I}) =
          ⟨e₂, hre₂, by simp⟩ := hsub.elim _ _
      have heq' : e₁ = e₂ := congrArg Subtype.val heq
      exact heq' ▸ hDe₁
    have hU_target := hU.strongest target htargetSig htargetDepth htargetEnt
    have he₂_target := (Interpretation.mem_eval_uliftPt J₀ target (thmUniform2E2 _ t₁ t₂)).mp
      ((entailsALCQ_iff.mp hU_target) (Interpretation.ulift.{0, u} J₀)
        (Interpretation.modelsALCQ_ulift hJ₀)
        (Interpretation.uliftPt.{0, u} J₀ (thmUniform2E2 _ t₁ t₂))
        ((Interpretation.mem_eval_uliftPt J₀ U (thmUniform2E2 _ t₁ t₂)).mpr hU_e₂))
    have he₂_ex : thmUniform2E2 ((n - 2) + 1) t₁ t₂ ∈ (Concept.existsRole lbRoleR D).eval J₀ := by
      rw [Concept.mem_eval_existsRole]
      exact ⟨thmUniform2Emb _ t₁ t₂ ⟨(n - 2) + 1, t₁⟩, ⟨rfl, Or.inl rfl⟩,
        (thmUniform2Model_embed _ t₁ t₂ D _).mpr hD₁⟩
    have he₂_all := (Concept.mem_eval_imp.mp he₂_target) he₂_ex
    rw [Concept.mem_eval_forallRole] at he₂_all
    have hDt₂ := he₂_all (thmUniform2Emb _ t₁ t₂ ⟨(n - 2) + 1, t₂⟩) ⟨rfl, Or.inr rfl⟩
    exact hD₂ ((thmUniform2Model_embed _ t₁ t₂ D _).mp hDt₂)

end Papers.arxiv_2507_15689
