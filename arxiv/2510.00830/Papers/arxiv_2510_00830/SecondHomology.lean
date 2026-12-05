module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Clément, "Structure groups and
   second homology groups of linear Alexander quandles", arXiv:2510.00830,
   https://arxiv.org/abs/2510.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2510_00830.NormalForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Second Homology of Linear Alexander Quandles

Formalization of Section 4.2 (`main.tex:868-984`), Introduction Theorem 3 (`main.tex:182-187`),
repaired Examples 1–3, and the verified compiled-source discrepancy counterexamples of *Structure
groups and second homology groups of linear Alexander quandles* (`arXiv:2510.00830v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_00830.kerDeg_isMulCommutative`: commutativity of
  `↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker`.
- `Papers.arxiv_2510_00830.kerDegTailHom`, `Papers.arxiv_2510_00830.orbitProj`,
  `Papers.arxiv_2510_00830.weightKerDegHom`, `Papers.arxiv_2510_00830.existsUnique_weightBar`,
  `Papers.arxiv_2510_00830.kerDeg_addEquiv_pullback`: pullback diagram and characterization of
  $\mathrm{Ker}(\varepsilon) \cong \mathbb{Z}^{m-1} \times_{\mathbb{Z}/m\mathbb{Z}}
  \mathbb{Z}/n\mathbb{Z}$.
- `Papers.arxiv_2510_00830.secondHomology_addEquiv_pi_pullback`,
  `Papers.arxiv_2510_00830.secondHomology_addEquiv_prod_subgroup`,
  `Papers.arxiv_2510_00830.secondHomology_addEquiv_prod_zmod`: pullback formula for
  $H_2^{\mathrm{Q}}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T))$ and repaired Main Theorem
  $H_2^{\mathrm{Q}}(X) \cong \mathbb{Z}^{(m-1)m} \oplus (\mathbb{Z}/\gcd(m, n/m)\mathbb{Z})^m$.
- `Papers.arxiv_2510_00830.example_prime_secondHomology_subsingleton`,
  `Papers.arxiv_2510_00830.example_two_primes_secondHomology_torsionFree`,
  `Papers.arxiv_2510_00830.example_prime_sq_secondHomology`: repaired Examples 1–3 with the
  necessary $T \neq \mathrm{id}$ hypotheses and non-trivial free part for $n = pq$.
- `Papers.arxiv_2510_00830.erratum_main_thm_counterexample_three`,
  `Papers.arxiv_2510_00830.erratum_main_thm_counterexample_six`,
  `Papers.arxiv_2510_00830.erratum_example_one_counterexample`,
  `Papers.arxiv_2510_00830.erratum_example_two_counterexample_id`,
  `Papers.arxiv_2510_00830.erratum_example_two_counterexample_neg`,
  `Papers.arxiv_2510_00830.erratum_example_three_counterexample`: genuine-carrier counterexamples
  for the errata in Introduction Theorem 3, Section 4.2 Theorem, and Examples 1–3.
-/

public section

namespace Papers.arxiv_2510_00830

/-! ### Abelianity of `Ker(ε)` (`main.tex:871-885`) -/

section KerDegAbelian

private theorem degHom_eq_zero_of_mem_ker_degMulHom {Q : Type*} [Rack Q]
    {g : Rack.EnvelGroup Q} (hg : g ∈ (degMulHom Q).ker) :
    degHom Q g = 0 :=
  (degHom_eq_zero_iff g).mpr (ker_degMulHom (Q := Q) ▸ hg)

/-- The degree-zero kernel `Ker(ε)` of `Quandle.AddAlexander (ZMod n) T` is abelian. -/
theorem kerDeg_isMulCommutative {n : ℕ} [NeZero n] (T : AddAut (ZMod n)) :
    IsMulCommutative ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker := by
  refine IsMulCommutative.of_comm fun g h ↦ Subtype.ext ?_
  apply normalFormHom_injective T
  have hdg : degHom (Quandle.AddAlexander (ZMod n) T) g.1 = 0 :=
    degHom_eq_zero_of_mem_ker_degMulHom g.2
  have hdh : degHom (Quandle.AddAlexander (ZMod n) T) h.1 = 0 :=
    degHom_eq_zero_of_mem_ker_degMulHom h.2
  apply LinearRightSemidirect.ext
  · simp only [Subgroup.coe_mul, map_mul, fstVecSD_mul, fstVecSD_normalFormHom]
    exact add_comm _ _
  · simp only [Subgroup.coe_mul, map_mul, sndVecSD_mul, fstVecSD_normalFormHom,
      sndVecSD_normalFormHom, sum_abVec_eq_degHom, hdg, hdh, zero_zsmul, AddAut.zero_apply]
    exact add_comm _ _

end KerDegAbelian

/-! ### Pullback Diagram and `Ker(ε)` Characterization (`main.tex:887-927`) -/

section KerDegMaps

variable {n : ℕ} (T : AddAut (ZMod n))

/-- Restriction of the weight map `ω : Ker(ε) →+ ZMod n`. -/
noncomputable def weightKerDegHom :
    Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker →+ ZMod n where
  toFun g := weight (ZMod n) T (Additive.toMul g).1
  map_zero' := by simp
  map_add' g₁ g₂ := by
    have hdg₂ : degHom (Quandle.AddAlexander (ZMod n) T) (Additive.toMul g₂).1 = 0 :=
      degHom_eq_zero_of_mem_ker_degMulHom (Additive.toMul g₂).2
    change weight (ZMod n) T ((Additive.toMul g₁).1 * (Additive.toMul g₂).1) = _
    rw [weight_mul, hdg₂, zero_zsmul, AddAut.zero_apply]

/-- Definitional unfolding of `weightKerDegHom`. -/
theorem weightKerDegHom_def :
    weightKerDegHom T =
      { toFun := fun g ↦ weight (ZMod n) T (Additive.toMul g).1
        map_zero' := by simp
        map_add' := fun g₁ g₂ ↦ by
          have hdg₂ : degHom (Quandle.AddAlexander (ZMod n) T) (Additive.toMul g₂).1 = 0 :=
            degHom_eq_zero_of_mem_ker_degMulHom (Additive.toMul g₂).2
          change weight (ZMod n) T ((Additive.toMul g₁).1 * (Additive.toMul g₂).1) = _
          rw [weight_mul, hdg₂, zero_zsmul, AddAut.zero_apply] } := by rfl

/-- Evaluation of `weightKerDegHom T` on `g`. -/
@[simp]
theorem weightKerDegHom_apply
    (g : Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker) :
    weightKerDegHom T g = weight (ZMod n) T (Additive.toMul g).1 := by rfl

/-- Surjectivity of `weightKerDegHom T` (`main.tex:903`). -/
theorem weightKerDegHom_surjective : Function.Surjective (weightKerDegHom T) := by
  intro x
  let h := (asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T x
  have hmem : h ∈ (degMulHom (Quandle.AddAlexander (ZMod n) T)).ker := by
    rw [ker_degMulHom, ← degHom_eq_zero_iff, degHom_mul, degHom_inv, degHom_asGen, degHom_asGen,
      neg_add_cancel]
  refine ⟨Additive.ofMul ⟨h, hmem⟩, ?_⟩
  rw [weightKerDegHom_apply, toMul_ofMul]
  change weight (ZMod n) T ((asGen (ZMod n) T 0)⁻¹ * asGen (ZMod n) T x) = x
  rw [weight_mul, weight_inv, weight_asGen, weight_asGen, degHom_asGen]
  simp

private noncomputable def extendTailVec (v : Fin ((oneSubHom T).range.index - 1) → ℤ) :
    Fin (oneSubHom T).range.index → ℤ :=
  fun i ↦ if hi : i.1 = 0 then -∑ j : Fin ((oneSubHom T).range.index - 1), v j
    else v ⟨i.1 - 1, by omega⟩

private theorem extendTailVec_succ (v : Fin ((oneSubHom T).range.index - 1) → ℤ)
    (j : Fin ((oneSubHom T).range.index - 1)) :
    extendTailVec T v ⟨j.1 + 1, by omega⟩ = v j := by
  simp [extendTailVec]

end KerDegMaps

section KerDegPullback

variable {n : ℕ} [NeZero n] (T : AddAut (ZMod n))

/-- Projection `α : Ker(ε) →+ ℤ^{m - 1}` dropping coordinate `0`, corresponding to
`(ε_{m-1}, ..., ε_1)`. -/
noncomputable def kerDegTailHom :
    Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker →+
      (Fin ((oneSubHom T).range.index - 1) → ℤ) where
  toFun g j := abVec T (Additive.toMul g).1 ⟨j.1 + 1, by omega⟩
  map_zero' := by ext j; simp
  map_add' g₁ g₂ := by ext j; simp [abVec_mul]

/-- Definitional unfolding of `kerDegTailHom`. -/
theorem kerDegTailHom_def :
    kerDegTailHom T =
      { toFun := fun g j ↦ abVec T (Additive.toMul g).1 ⟨j.1 + 1, by omega⟩
        map_zero' := by ext j; simp
        map_add' := fun g₁ g₂ ↦ by ext j; simp [abVec_mul] } := by rfl

/-- Evaluation of `kerDegTailHom T` at `g` and index `j`. -/
@[simp]
theorem kerDegTailHom_apply
    (g : Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker)
    (j : Fin ((oneSubHom T).range.index - 1)) :
    kerDegTailHom T g j = abVec T (Additive.toMul g).1 ⟨j.1 + 1, by omega⟩ := by rfl

/-- Orbit projection `p : ZMod n →+ ZMod m`. -/
noncomputable def orbitProj : ZMod n →+ ZMod (oneSubHom T).range.index :=
  (ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index)).toAddMonoidHom

/-- Definitional unfolding of `orbitProj`. -/
theorem orbitProj_def :
    orbitProj T =
      (ZMod.castHom (oneSubHom_range_index_dvd T)
        (ZMod (oneSubHom T).range.index)).toAddMonoidHom := by rfl

/-- Evaluation of `orbitProj T` on `x : ZMod n`. -/
@[simp]
theorem orbitProj_apply (x : ZMod n) :
    orbitProj T x = ZMod.castHom (oneSubHom_range_index_dvd T) (ZMod (oneSubHom T).range.index) x :=
  by rfl

/-- Surjectivity of `orbitProj T`. -/
theorem orbitProj_surjective : Function.Surjective (orbitProj T) :=
  ZMod.castHom_surjective (oneSubHom_range_index_dvd T)

/-- An element `x : ZMod n` lies in `ker (orbitProj T)` iff `x ∈ (oneSubHom T).range`. -/
theorem orbitProj_eq_zero_iff (x : ZMod n) :
    orbitProj T x = 0 ↔ x ∈ (oneSubHom T).range := by
  rw [orbitProj_def, ← AddMonoidHom.mem_ker,
    ker_castHom_eq_zmultiples (oneSubHom_range_index_dvd T), ← oneSubHom_range_eq_zmultiples T]

private lemma sum_fin_pos_split {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 0 < m)
    (f : Fin m → A) :
    ∑ i : Fin m, f i = f ⟨0, hm⟩ + ∑ j : Fin (m - 1), f ⟨j.1 + 1, by omega⟩ := by
  have hk : m - 1 + 1 = m := by omega
  rw [← Equiv.sum_comp (finCongr hk), Fin.sum_univ_succ]
  rfl

private theorem sum_extendTailVec (v : Fin ((oneSubHom T).range.index - 1) → ℤ) :
    ∑ i : Fin (oneSubHom T).range.index, extendTailVec T v i = 0 := by
  rw [sum_fin_pos_split (oneSubHom_range_index_pos T)]
  have h0 : extendTailVec T v ⟨0, oneSubHom_range_index_pos T⟩ =
      -∑ j : Fin ((oneSubHom T).range.index - 1), v j := by
    simp [extendTailVec]
  have htail :
      (∑ j : Fin ((oneSubHom T).range.index - 1), extendTailVec T v ⟨j.1 + 1, by omega⟩) =
        ∑ j : Fin ((oneSubHom T).range.index - 1), v j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [extendTailVec]
  rw [h0, htail, neg_add_cancel]

/-- Surjectivity of `kerDegTailHom T` (`main.tex:902`). -/
theorem kerDegTailHom_surjective : Function.Surjective (kerDegTailHom T) := by
  intro v
  let v' := extendTailVec T v
  have hmem : normalFormWord T v' 0 ∈
      (degMulHom (Quandle.AddAlexander (ZMod n) T)).ker := by
    rw [ker_degMulHom, ← degHom_eq_zero_iff, degHom_normalFormWord]
    exact sum_extendTailVec T v
  refine ⟨Additive.ofMul ⟨normalFormWord T v' 0, hmem⟩, ?_⟩
  ext j
  rw [kerDegTailHom_apply, toMul_ofMul, abVec_normalFormWord]
  exact extendTailVec_succ T v j

/-- Commutativity of the pullback square:
`weightBar m ∘ kerDegTailHom T = orbitProj T ∘ weightKerDegHom T`. -/
theorem weightBar_comp_kerDegTailHom :
    (weightBar (oneSubHom T).range.index).comp (kerDegTailHom T) =
      (orbitProj T).comp (weightKerDegHom T) := by
  apply AddMonoidHom.ext
  intro g
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, weightBar_apply, orbitProj_apply,
    weightKerDegHom_apply, castHom_weight_eq_sum_abVec T (Additive.toMul g).1,
    sum_fin_pos_split (oneSubHom_range_index_pos T)]
  simp [kerDegTailHom_apply]

/-- Existence and uniqueness of `ωbar` completing the pullback square (`main.tex:887-898`). -/
theorem existsUnique_weightBar :
    ∃! ωbar : (Fin ((oneSubHom T).range.index - 1) → ℤ) →+ ZMod (oneSubHom T).range.index,
      ωbar.comp (kerDegTailHom T) = (orbitProj T).comp (weightKerDegHom T) := by
  refine ⟨weightBar (oneSubHom T).range.index, weightBar_comp_kerDegTailHom T, ?_⟩
  intro ωbar hω
  apply AddMonoidHom.ext
  intro v
  obtain ⟨g, rfl⟩ := kerDegTailHom_surjective T v
  have h1 := DFunLike.congr_fun hω g
  have h2 := DFunLike.congr_fun (weightBar_comp_kerDegTailHom T) g
  rw [AddMonoidHom.comp_apply] at h1 h2
  exact h1.trans h2.symm

/-- Surjectivity of `weightBar m` (`main.tex:917`). -/
theorem weightBar_surjective : Function.Surjective (weightBar (oneSubHom T).range.index) := by
  intro y
  obtain ⟨a, rfl⟩ := orbitProj_surjective T y
  obtain ⟨g, rfl⟩ := weightKerDegHom_surjective T a
  refine ⟨kerDegTailHom T g, ?_⟩
  exact DFunLike.congr_fun (weightBar_comp_kerDegTailHom T) g

/-- Pullback isomorphism `Ker(ε) ≃+ homPullback (weightBar m) (orbitProj T)`
(`main.tex:921-926`). -/
noncomputable def kerDeg_addEquiv_pullback :
    Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker ≃+
      homPullback (weightBar (oneSubHom T).range.index) (orbitProj T) :=
  let φ : Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker →+
      homPullback (weightBar (oneSubHom T).range.index) (orbitProj T) :=
    { toFun := fun g ↦
        ⟨(kerDegTailHom T g, weightKerDegHom T g), by
          rw [mem_homPullback, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
            weightBar_comp_kerDegTailHom]⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero (kerDegTailHom T))
        (map_zero (weightKerDegHom T)))
      map_add' := fun g₁ g₂ ↦
        Subtype.ext (Prod.ext (map_add (kerDegTailHom T) g₁ g₂)
          (map_add (weightKerDegHom T) g₁ g₂)) }
  AddEquiv.ofBijective φ <| by
    constructor
    · intro g₁ g₂ h
      have htail : kerDegTailHom T g₁ = kerDegTailHom T g₂ :=
        congrArg (fun x ↦ x.1.1) h
      have hwt : weightKerDegHom T g₁ = weightKerDegHom T g₂ :=
        congrArg (fun x ↦ x.1.2) h
      have hab : abVec T (Additive.toMul g₁).1 = abVec T (Additive.toMul g₂).1 := by
        have hsum1 : ∑ i, abVec T (Additive.toMul g₁).1 i = 0 := by
          rw [sum_abVec_eq_degHom]
          exact degHom_eq_zero_of_mem_ker_degMulHom (Additive.toMul g₁).2
        have hsum2 : ∑ i, abVec T (Additive.toMul g₂).1 i = 0 := by
          rw [sum_abVec_eq_degHom]
          exact degHom_eq_zero_of_mem_ker_degMulHom (Additive.toMul g₂).2
        rw [sum_fin_pos_split (oneSubHom_range_index_pos T)] at hsum1 hsum2
        have htail_sum :
            (∑ j : Fin ((oneSubHom T).range.index - 1),
                abVec T (Additive.toMul g₁).1 ⟨j.1 + 1, by omega⟩) =
              ∑ j : Fin ((oneSubHom T).range.index - 1),
                abVec T (Additive.toMul g₂).1 ⟨j.1 + 1, by omega⟩ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact congrFun htail j
        ext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, oneSubHom_range_index_pos T⟩ := Fin.ext hi
          rw [hi0]
          linarith
        · have hi_lt : i.1 < (oneSubHom T).range.index := i.isLt
          have hij : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hij]
          exact congrFun htail ⟨i.1 - 1, by omega⟩
      have hnorm :
          normalFormHom T (Additive.toMul g₁).1 = normalFormHom T (Additive.toMul g₂).1 := by
        apply LinearRightSemidirect.ext
        · simpa [fstVecSD_normalFormHom] using hab
        · simpa [sndVecSD_normalFormHom, weightKerDegHom_apply] using hwt
      exact Additive.toMul.injective (Subtype.ext (normalFormHom_injective T hnorm))
    · rintro ⟨⟨v, a⟩, hp⟩
      rw [mem_homPullback] at hp
      let v' := extendTailVec T v
      let h₀ := normalFormWord T v' 0
      have hh₀ : h₀ ∈ (degMulHom (Quandle.AddAlexander (ZMod n) T)).ker := by
        rw [ker_degMulHom, ← degHom_eq_zero_iff, degHom_normalFormWord]
        exact sum_extendTailVec T v
      have hproj : orbitProj T (weight (ZMod n) T h₀) = orbitProj T a := by
        have hcomp := DFunLike.congr_fun (weightBar_comp_kerDegTailHom T)
          (Additive.ofMul ⟨h₀, hh₀⟩)
        have htail : kerDegTailHom T (Additive.ofMul ⟨h₀, hh₀⟩) = v := by
          ext j
          rw [kerDegTailHom_apply, toMul_ofMul, abVec_normalFormWord]
          exact extendTailVec_succ T v j
        rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, htail,
          weightKerDegHom_apply, toMul_ofMul] at hcomp
        exact hcomp.symm.trans hp
      have hdiff : a - weight (ZMod n) T h₀ ∈ (oneSubHom T).range := by
        rw [← orbitProj_eq_zero_iff T, map_sub, hproj, sub_self]
      obtain ⟨c, hc⟩ := hdiff
      have hc' : c - T c = a - weight (ZMod n) T h₀ := by
        simpa [oneSubHom_apply] using hc
      let g := normalFormWord T v' c
      have hg : g ∈ (degMulHom (Quandle.AddAlexander (ZMod n) T)).ker := by
        rw [ker_degMulHom, ← degHom_eq_zero_iff, degHom_normalFormWord]
        exact sum_extendTailVec T v
      refine ⟨Additive.ofMul ⟨g, hg⟩, Subtype.ext ?_⟩
      apply Prod.ext
      · change kerDegTailHom T (Additive.ofMul ⟨g, hg⟩) = v
        ext j
        rw [kerDegTailHom_apply, toMul_ofMul, abVec_normalFormWord]
        exact extendTailVec_succ T v j
      · change weight (ZMod n) T (normalFormWord T v' c) = a
        have hw0 : weight (ZMod n) T h₀ =
            ∑ i : Fin (oneSubHom T).range.index,
              ((∑ j ∈ Finset.Iio i, v' j) • T) (geomSumT T (v' i) (i.1 : ZMod n)) := by
          change weight (ZMod n) T (normalFormWord T v' 0) = _
          rw [weight_normalFormWord, map_zero, sub_zero, add_zero]
        rw [weight_normalFormWord, ← hw0, hc', add_sub_cancel]

@[simp]
theorem kerDeg_addEquiv_pullback_apply
    (g : Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker) :
    (kerDeg_addEquiv_pullback T g : (Fin ((oneSubHom T).range.index - 1) → ℤ) × ZMod n) =
      (kerDegTailHom T g, weightKerDegHom T g) := by rfl

end KerDegPullback

/-! ### Second Homology Pullback and Repaired Main Theorem (`main.tex:930-971`, `182-187`) -/

section SecondHomologyTheorem

variable {n : ℕ} [NeZero n] (T : AddAut (ZMod n))

private noncomputable def stabKerToPullbackHom :
    Additive ↥(Rack.envelStabilizer (Quandle.AddAlexander (ZMod n) T) (.ofVal 0) ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander (ZMod n) T)).ker) →+
      homPullback (weightBar (oneSubHom T).range.index) (kerProj T) where
  toFun x :=
    let g : Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker :=
      Additive.ofMul
        ⟨(Additive.toMul x).1,
          (ker_degMulHom (Q := Quandle.AddAlexander (ZMod n) T)).symm ▸ (Additive.toMul x).2.2⟩
    have hker : weightKerDegHom T g ∈ (oneSubHom T).ker := by
      have hmem := (mem_envelStabilizer_inf_ker_iff (ZMod n) T (.ofVal 0)).mp (Additive.toMul x).2
      rw [AddMonoidHom.mem_ker, oneSubHom_apply]
      exact hmem.1
    ⟨(kerDegTailHom T g, ⟨weightKerDegHom T g, hker⟩), by
      rw [mem_homPullback, kerProj_apply, ← orbitProj_apply,
        ← AddMonoidHom.comp_apply (weightBar _), ← AddMonoidHom.comp_apply (orbitProj T),
        weightBar_comp_kerDegTailHom]⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_zero (kerDegTailHom T)
    · apply Subtype.ext
      exact map_zero (weightKerDegHom T)
  map_add' x₁ x₂ := by
    let incl :
        Additive ↥(Rack.envelStabilizer (Quandle.AddAlexander (ZMod n) T) (.ofVal 0) ⊓
            (Rack.envelAugmentation (Quandle.AddAlexander (ZMod n) T)).ker) →+
          Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker :=
      { toFun := fun x ↦ Additive.ofMul
          ⟨(Additive.toMul x).1,
            (ker_degMulHom (Q := Quandle.AddAlexander (ZMod n) T)).symm ▸ (Additive.toMul x).2.2⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    apply Subtype.ext
    apply Prod.ext
    · exact map_add ((kerDegTailHom T).comp incl) x₁ x₂
    · apply Subtype.ext
      exact map_add ((weightKerDegHom T).comp incl) x₁ x₂

private noncomputable def stabKerEquivPullback :
    Additive ↥(Rack.envelStabilizer (Quandle.AddAlexander (ZMod n) T) (.ofVal 0) ⊓
        (Rack.envelAugmentation (Quandle.AddAlexander (ZMod n) T)).ker) ≃+
      homPullback (weightBar (oneSubHom T).range.index) (kerProj T) :=
  AddEquiv.ofBijective (stabKerToPullbackHom T) <| by
    constructor
    · intro x₁ x₂ h
      let incl :
          Additive ↥(Rack.envelStabilizer (Quandle.AddAlexander (ZMod n) T) (.ofVal 0) ⊓
              (Rack.envelAugmentation (Quandle.AddAlexander (ZMod n) T)).ker) →
            Additive ↥(degMulHom (Quandle.AddAlexander (ZMod n) T)).ker :=
        fun x ↦ Additive.ofMul
          ⟨(Additive.toMul x).1,
            (ker_degMulHom (Q := Quandle.AddAlexander (ZMod n) T)).symm ▸ (Additive.toMul x).2.2⟩
      have h1 : kerDegTailHom T (incl x₁) = kerDegTailHom T (incl x₂) :=
        congrArg (fun p ↦ p.1.1) h
      have h2 : weightKerDegHom T (incl x₁) = weightKerDegHom T (incl x₂) :=
        congrArg (fun p ↦ p.1.2.1) h
      have hpull :
          kerDeg_addEquiv_pullback T (incl x₁) = kerDeg_addEquiv_pullback T (incl x₂) := by
        apply Subtype.ext
        apply Prod.ext <;> simp [kerDeg_addEquiv_pullback_apply, h1, h2]
      have hincl := (kerDeg_addEquiv_pullback T).injective hpull
      exact Additive.toMul.injective (Subtype.ext (congrArg (fun g ↦ (Additive.toMul g).1) hincl))
    · rintro ⟨⟨v, ⟨a, ha⟩⟩, hp⟩
      have hz : weightBar (oneSubHom T).range.index v = orbitProj T a := by
        simpa [kerProj_apply] using mem_homPullback.mp hp
      obtain ⟨g, hg⟩ := (kerDeg_addEquiv_pullback T).surjective
        ⟨(v, a), mem_homPullback.mpr hz⟩
      have htail : kerDegTailHom T g = v := by
        simpa [kerDeg_addEquiv_pullback_apply] using congrArg (fun p ↦ p.1.1) hg
      have hwt : weightKerDegHom T g = a := by
        simpa [kerDeg_addEquiv_pullback_apply] using congrArg (fun p ↦ p.1.2) hg
      have hmem : (Additive.toMul g).1 ∈
          Rack.envelStabilizer (Quandle.AddAlexander (ZMod n) T) (.ofVal 0) ⊓
            (Rack.envelAugmentation (Quandle.AddAlexander (ZMod n) T)).ker := by
        rw [mem_envelStabilizer_inf_ker_iff (ZMod n) T (.ofVal 0)]
        refine ⟨?_, degHom_eq_zero_of_mem_ker_degMulHom (Additive.toMul g).2⟩
        change weightKerDegHom T g - T (weightKerDegHom T g) = 0
        rw [hwt]
        have ha' := AddMonoidHom.mem_ker.mp ha
        rwa [oneSubHom_apply] at ha'
      refine ⟨Additive.ofMul ⟨(Additive.toMul g).1, hmem⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact htail
      · exact Subtype.ext hwt

/-- Pullback form of second quandle homology (`cor:H2` at `main.tex:930-936`):
$H_2^{\mathrm{Q}}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T)) \simeq+
(\mathrm{Fin}\ m \to \mathbb{Z}^{m-1} \times_{\mathbb{Z}/m\mathbb{Z}} \mathrm{Ker}(1-T))$. -/
noncomputable def secondHomology_addEquiv_pi_pullback :
    Quandle.SecondHomology (Quandle.AddAlexander (ZMod n) T) ≃+
      (Fin (oneSubHom T).range.index →
        homPullback (weightBar (oneSubHom T).range.index) (kerProj T)) :=
  (secondHomologyEquivFinOfEquiv (ZMod n) T (linearOrbitEquivFin T) (.ofVal 0)).trans
    (AddEquiv.piCongrRight fun _ ↦ stabKerEquivPullback T)

private def piProdAddEquiv (ι A B : Type*) [Add A] [Add B] :
    (ι → A × B) ≃+ (ι → A) × (ι → B) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piFinProdAddEquiv (a b : ℕ) :
    (Fin a → Fin b → ℤ) ≃+ (Fin (b * a) → ℤ) :=
  (AddEquiv.curry (Fin a) (Fin b) ℤ).symm.trans
    (AddEquiv.arrowCongr ((Equiv.prodComm (Fin a) (Fin b)).trans finProdFinEquiv)
      (AddEquiv.refl ℤ))

/-- Repaired Main Theorem in subgroup-intersection form (`main.tex:967`):
$H_2^{\mathrm{Q}}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T)) \simeq+
\mathbb{Z}^{(m-1)m} \times (\mathrm{Ker}(1-T) \cap \mathrm{Im}(1-T))^m$. -/
noncomputable def secondHomology_addEquiv_prod_subgroup :
    Quandle.SecondHomology (Quandle.AddAlexander (ZMod n) T) ≃+
      (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ) ×
        (Fin (oneSubHom T).range.index → ↥((oneSubHom T).ker ⊓ (oneSubHom T).range)) :=
  let step1 : homPullback (weightBar (oneSubHom T).range.index) (kerProj T) ≃+
      (Fin ((oneSubHom T).range.index - 1) → ℤ) ×
        ↥((oneSubHom T).ker ⊓ (oneSubHom T).range) :=
    (weightBarPullbackEquiv T).trans
      ((AddEquiv.refl _).prodCongr (kerInfRangeEquivZMod T).symm)
  (secondHomology_addEquiv_pi_pullback T).trans
    ((AddEquiv.piCongrRight fun _ ↦ step1).trans
      ((piProdAddEquiv _ _ _).trans
        ((piFinProdAddEquiv (oneSubHom T).range.index
          ((oneSubHom T).range.index - 1)).prodCongr (AddEquiv.refl _))))

/-- Repaired Main Theorem (`main.tex:182-187`, `939-944`, `968`):
$H_2^{\mathrm{Q}}(\mathrm{Al}(\mathbb{Z}/n\mathbb{Z}, T)) \simeq+
\mathbb{Z}^{(m-1)m} \times (\mathbb{Z}/\gcd(m, n/m)\mathbb{Z})^m$. -/
noncomputable def secondHomology_addEquiv_prod_zmod :
    Quandle.SecondHomology (Quandle.AddAlexander (ZMod n) T) ≃+
      (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ) ×
        (Fin (oneSubHom T).range.index →
          ZMod (Nat.gcd (oneSubHom T).range.index (n / (oneSubHom T).range.index))) :=
  (secondHomology_addEquiv_prod_subgroup T).trans
    ((AddEquiv.refl _).prodCongr (AddEquiv.piCongrRight fun _ ↦ kerInfRangeEquivZMod T))

end SecondHomologyTheorem

/-! ### Repaired Examples 1–3 (`main.tex:973-984`) -/

section RepairedExamples

/-- Orbit index equals `1` iff `1 - T` is bijective on `ZMod n`. -/
theorem oneSubHom_range_index_eq_one_iff {n : ℕ} [NeZero n] (T : AddAut (ZMod n)) :
    (oneSubHom T).range.index = 1 ↔ Function.Bijective (oneSubHom T) := by
  rw [AddSubgroup.index_eq_one, AddMonoidHom.range_eq_top]
  exact ⟨fun h ↦ ⟨(Finite.injective_iff_surjective).mpr h, h⟩, fun h ↦ h.2⟩

/-- Orbit index equals `n` iff `T = AddEquiv.refl (ZMod n)`. -/
theorem oneSubHom_range_index_eq_card_iff {n : ℕ} [NeZero n] (T : AddAut (ZMod n)) :
    (oneSubHom T).range.index = n ↔ T = AddEquiv.refl (ZMod n) := by
  constructor
  · intro hm
    have hcard : Nat.card ↥(oneSubHom T).range = 1 := by
      rw [card_oneSubHom_range T, hm, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n))]
    have hsub : Subsingleton ↥(oneSubHom T).range := (Nat.card_eq_one_iff_unique.mp hcard).1
    ext x
    have h0 : (⟨oneSubHom T x, ⟨x, rfl⟩⟩ : ↥(oneSubHom T).range) = 0 := Subsingleton.elim _ _
    have hx : x - T x = 0 := by simpa [oneSubHom_apply] using congrArg Subtype.val h0
    exact (sub_eq_zero.mp hx).symm
  · intro hT
    subst hT
    have hbot : (oneSubHom (AddEquiv.refl (ZMod n))).range = ⊥ := by
      ext y
      simp only [AddMonoidHom.mem_range, oneSubHom_apply, AddEquiv.refl_apply, sub_self,
        AddSubgroup.mem_bot, exists_const, eq_comm]
    rw [hbot, AddSubgroup.index_bot, Nat.card_zmod]

private def addEquivFinCongr {a b : ℕ} (h : a = b) : (Fin a → ℤ) ≃+ (Fin b → ℤ) :=
  AddEquiv.arrowCongr (finCongr h) (AddEquiv.refl ℤ)

private def addEquivZModCongr {m₁ m₂ a b : ℕ} (hm : m₁ = m₂) (hk : a = b) :
    (Fin m₁ → ZMod a) ≃+ (Fin m₂ → ZMod b) :=
  AddEquiv.arrowCongr (finCongr hm) (RingEquiv.toAddEquiv (ZMod.ringEquivCongr hk))

/-- Repaired Example 1 (`main.tex:976-977`): when `n = p` is prime and `T ≠ AddEquiv.refl _`,
`m = 1` and $H_2^{\mathrm{Q}}(\mathrm{Al}(\mathbb{Z}/p\mathbb{Z}, T)) = \{0\}$. -/
theorem example_prime_secondHomology_subsingleton {p : ℕ} [Fact p.Prime]
    (T : AddAut (ZMod p)) (hT : T ≠ AddEquiv.refl (ZMod p)) :
    (oneSubHom T).range.index = 1 ∧
      Subsingleton (Quandle.SecondHomology (Quandle.AddAlexander (ZMod p) T)) := by
  have hp : p.Prime := Fact.out
  have hm_dvd : (oneSubHom T).range.index ∣ p := oneSubHom_range_index_dvd T
  have hm : (oneSubHom T).range.index = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hm_dvd with h1 | hp'
    · exact h1
    · exact absurd ((oneSubHom_range_index_eq_card_iff T).mp hp') hT
  refine ⟨hm, ?_⟩
  have he := secondHomology_addEquiv_prod_zmod T
  have hfree : Subsingleton
      (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ) := by
    rw [hm]
    simp only [Nat.sub_self, zero_mul]
    infer_instance
  have htors : Subsingleton
      (Fin (oneSubHom T).range.index →
        ZMod (Nat.gcd (oneSubHom T).range.index (p / (oneSubHom T).range.index))) := by
    rw [hm, Nat.gcd_one_left]
    infer_instance
  exact he.toEquiv.subsingleton

private lemma dvd_prime_mul_prime {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : m ∣ p * q) :
    m = 1 ∨ m = p ∨ m = q ∨ m = p * q := by
  by_cases hpm : p ∣ m
  · obtain ⟨k, rfl⟩ := hpm
    have hk : k ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos hm
    rcases hq.eq_one_or_self_of_dvd k hk with rfl | rfl
    · exact Or.inr (Or.inl (mul_one p))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
    have hmq : m ∣ q := hcop.dvd_of_dvd_mul_left hm
    rcases hq.eq_one_or_self_of_dvd m hmq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- Repaired Example 2 (`main.tex:978-980`): for distinct primes `p ≠ q`, if
`T ≠ AddEquiv.refl _` and `1 - T` is not bijective, then `m ∈ {p, q}` and
$H_2^{\mathrm{Q}}(X) \cong \mathbb{Z}^{(m-1)m}$ (torsion-free, of positive rank $\ge 2$). -/
theorem example_two_primes_secondHomology_torsionFree {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (T : AddAut (ZMod (p * q))) (hT : T ≠ AddEquiv.refl (ZMod (p * q)))
    (hnb : ¬ Function.Bijective (oneSubHom T)) :
    ((oneSubHom T).range.index = p ∨ (oneSubHom T).range.index = q) ∧
      Nonempty (Quandle.SecondHomology (Quandle.AddAlexander (ZMod (p * q)) T) ≃+
        (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ)) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hm_dvd : (oneSubHom T).range.index ∣ p * q := oneSubHom_range_index_dvd T
  have hm_ne1 : (oneSubHom T).range.index ≠ 1 :=
    mt (oneSubHom_range_index_eq_one_iff T).mp hnb
  have hm_nepq : (oneSubHom T).range.index ≠ p * q :=
    mt (oneSubHom_range_index_eq_card_iff T).mp hT
  have hm : (oneSubHom T).range.index = p ∨ (oneSubHom T).range.index = q := by
    rcases dvd_prime_mul_prime hp hq hm_dvd with h1 | hp' | hq' | hpq'
    · exact absurd h1 hm_ne1
    · exact Or.inl hp'
    · exact Or.inr hq'
    · exact absurd hpq' hm_nepq
  have hgcd : Nat.gcd (oneSubHom T).range.index ((p * q) / (oneSubHom T).range.index) = 1 := by
    rcases hm with hp' | hq'
    · rw [hp', Nat.mul_div_right q hp.pos]
      exact (hp.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)).gcd_eq_one
    · rw [hq', Nat.mul_div_left p hq.pos]
      exact (hq.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm).gcd_eq_one
  have htors_sub :
      Subsingleton (Fin (oneSubHom T).range.index →
        ZMod (Nat.gcd (oneSubHom T).range.index ((p * q) / (oneSubHom T).range.index))) := by
    rw [hgcd]
    infer_instance
  refine ⟨hm, ⟨(secondHomology_addEquiv_prod_zmod T).trans ?_⟩⟩
  exact
    { toFun := fun x ↦ x.1
      invFun := fun v ↦ (v, 0)
      left_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- In Example 2, `H₂` has no nonzero finite-order elements. -/
theorem example_two_primes_secondHomology_no_torsion {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (T : AddAut (ZMod (p * q))) (hT : T ≠ AddEquiv.refl (ZMod (p * q)))
    (hnb : ¬ Function.Bijective (oneSubHom T)) :
    ∀ x : Quandle.SecondHomology (Quandle.AddAlexander (ZMod (p * q)) T),
      x ≠ 0 → ¬ IsOfFinAddOrder x := by
  obtain ⟨_, ⟨e⟩⟩ := example_two_primes_secondHomology_torsionFree hpq T hT hnb
  intro x hx hfin
  have hfin_e : IsOfFinAddOrder (e x) := e.toAddMonoidHom.isOfFinAddOrder hfin
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin_e
  obtain ⟨k, hkpos, hk⟩ := hfin_e
  have h0 : e x = 0 := by
    ext i
    have hki : (k : ℤ) * e x i = 0 := by
      simpa [nsmul_eq_mul] using congrFun hk i
    exact (mul_eq_zero.mp hki).resolve_left (Int.natCast_ne_zero.mpr hkpos.ne')
  exact hx (e.injective (h0.trans e.map_zero.symm))

/-- Bijective branch of Example 2: when `1 - T` is bijective on `ZMod (p * q)`, `m = 1` and
`H₂ = {0}`. -/
theorem example_two_primes_secondHomology_bijective {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (T : AddAut (ZMod (p * q))) (hb : Function.Bijective (oneSubHom T)) :
    (oneSubHom T).range.index = 1 ∧
      Subsingleton (Quandle.SecondHomology (Quandle.AddAlexander (ZMod (p * q)) T)) := by
  have : NeZero (p * q) :=
    ⟨Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero⟩
  have hm : (oneSubHom T).range.index = 1 := (oneSubHom_range_index_eq_one_iff T).mpr hb
  refine ⟨hm, ?_⟩
  have he := secondHomology_addEquiv_prod_zmod T
  have hfree : Subsingleton
      (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ) := by
    rw [hm]; simp only [Nat.sub_self, zero_mul]; infer_instance
  have htors : Subsingleton
      (Fin (oneSubHom T).range.index →
        ZMod (Nat.gcd (oneSubHom T).range.index ((p * q) / (oneSubHom T).range.index))) := by
    rw [hm, Nat.gcd_one_left]; infer_instance
  exact he.toEquiv.subsingleton

/-- Repaired Example 3 (`main.tex:981-983`): when `n = p ^ 2`, `T ≠ AddEquiv.refl _`, and
`1 - T` is not bijective, we have `m = p` and $H_2^{\mathrm{Q}}(X) \cong \mathbb{Z}^{(p-1)p}
\oplus (\mathbb{Z}/p\mathbb{Z})^p$. -/
theorem example_prime_sq_secondHomology (p : ℕ) [Fact p.Prime]
    (T : AddAut (ZMod (p ^ 2))) (hT : T ≠ AddEquiv.refl (ZMod (p ^ 2)))
    (hnb : ¬ Function.Bijective (oneSubHom T)) :
    (oneSubHom T).range.index = p ∧
      Nonempty (Quandle.SecondHomology (Quandle.AddAlexander (ZMod (p ^ 2)) T) ≃+
        (Fin ((p - 1) * p) → ℤ) × (Fin p → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hm_dvd : (oneSubHom T).range.index ∣ p ^ 2 := oneSubHom_range_index_dvd T
  have hm_ne1 : (oneSubHom T).range.index ≠ 1 :=
    mt (oneSubHom_range_index_eq_one_iff T).mp hnb
  have hm_nep2 : (oneSubHom T).range.index ≠ p ^ 2 :=
    mt (oneSubHom_range_index_eq_card_iff T).mp hT
  have hm : (oneSubHom T).range.index = p := by
    obtain ⟨k, hk2, hmk⟩ := (Nat.dvd_prime_pow hp).mp hm_dvd
    interval_cases k
    · exact absurd (by simpa using hmk) hm_ne1
    · simpa using hmk
    · exact absurd hmk hm_nep2
  have hgcd : Nat.gcd (oneSubHom T).range.index (p ^ 2 / (oneSubHom T).range.index) = p := by
    rw [hm, pow_two, Nat.mul_div_cancel_left p hp.pos, Nat.gcd_self]
  refine ⟨hm, ⟨(secondHomology_addEquiv_prod_zmod T).trans ?_⟩⟩
  exact (addEquivFinCongr (by rw [hm])).prodCongr (addEquivZModCongr hm hgcd)

end RepairedExamples

/-! ### Genuine-Carrier Errata Counterexamples (`main.tex:185, 942, 968, 976-983`) -/

section ErrataCounterexamples

private theorem zmod3_neg_index :
    (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index = 1 := by
  rw [oneSubHom_range_index_eq_one_iff]
  refine ⟨(Finite.injective_iff_surjective).mpr ?_, ?_⟩
  all_goals
    intro y
    refine ⟨2 * y, ?_⟩
    rw [oneSubHom_apply, AddEquiv.neg_apply]
    have h4 : (4 : ZMod 3) = 1 := by decide
    calc 2 * y - -(2 * y) = y * 4 := by ring
      _ = y := by rw [h4, mul_one]

private theorem zmod6_neg_range_eq :
    (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range =
      AddSubgroup.zmultiples (2 : ZMod 6) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨k, ?_⟩
    dsimp only
    rw [oneSubHom_apply, AddEquiv.neg_apply, zsmul_eq_mul]
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ZMod 6), ?_⟩
    dsimp only
    rw [oneSubHom_apply, AddEquiv.neg_apply, zsmul_eq_mul]
    ring

private theorem zmod6_neg_index :
    (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index = 2 := by
  have hcard : Nat.card ↥(oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range = 3 := by
    rw [zmod6_neg_range_eq, Nat.card_zmultiples,
      show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl, ZMod.addOrderOf_coe 2 (by decide)]
    decide
  have hdiv : 6 / (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index = 3 :=
    (card_oneSubHom_range _).symm.trans hcard
  have hdvd : (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index ∣ 6 :=
    oneSubHom_range_index_dvd _
  have hmul :
      (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index *
          (6 / (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index) = 6 :=
    Nat.mul_div_cancel' hdvd
  rw [hdiv] at hmul
  omega

/-- Erratum counterexample (`n = 3, T = -id`) against the literal paper formula
`H₂(X) ≅ ℤ^((m-1)m) ⊕ [gcd(m, n/m) Z_n]^m` (`main.tex:185, 942, 968`): here `m = 1` and
`H₂(X)` has cardinality `1`, whereas the literal RHS has cardinality `3`. -/
theorem erratum_main_thm_counterexample_three :
    let T : AddAut (ZMod 3) := AddEquiv.neg (ZMod 3)
    let m := (oneSubHom T).range.index
    m = 1 ∧
      ¬ Nonempty (Quandle.SecondHomology (Quandle.AddAlexander (ZMod 3) T) ≃+
        (Fin ((m - 1) * m) → ℤ) ×
          (Fin m → ↥(AddSubgroup.zmultiples ((Nat.gcd m (3 / m) : ℕ) : ZMod 3)))) := by
  dsimp only
  have hm : (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index = 1 :=
    zmod3_neg_index
  refine ⟨hm, ?_⟩
  rintro ⟨e⟩
  have htrue := secondHomology_addEquiv_prod_zmod (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))
  have hsub_free :
      Subsingleton
        (Fin (((oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index - 1) *
          (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index) → ℤ) := by
    rw [hm]; simp only [Nat.sub_self, zero_mul]; infer_instance
  have hsub_tors : Subsingleton
      (Fin (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index →
        ZMod (Nat.gcd (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index
          (3 / (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index))) := by
    rw [hm, Nat.gcd_one_left]; infer_instance
  have hsub_h2 : Subsingleton (Quandle.SecondHomology
      (Quandle.AddAlexander (ZMod 3) (AddEquiv.neg (ZMod 3)))) :=
    htrue.toEquiv.subsingleton
  have hsub_rhs : Subsingleton
      ((Fin (((oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index - 1) *
        (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index) → ℤ) ×
        (Fin (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index →
          ↥(AddSubgroup.zmultiples
            ((Nat.gcd (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index
              (3 / (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index) : ℕ) :
              ZMod 3)))) :=
    e.symm.toEquiv.subsingleton
  have hx : ((0 : Fin (((oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index - 1) *
        (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index) → ℤ),
      fun _ : Fin (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index ↦
        (⟨1, by rw [hm, Nat.gcd_one_left]; exact AddSubgroup.mem_zmultiples _⟩ :
          ↥(AddSubgroup.zmultiples
            ((Nat.gcd (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index
              (3 / (oneSubHom (AddEquiv.neg (ZMod 3) : AddAut (ZMod 3))).range.index) : ℕ) :
              ZMod 3)))) = 0 :=
    Subsingleton.elim _ _
  have h10 := congrArg (fun p ↦ (p.2 ⟨0, by rw [hm]; omega⟩).1) hx
  have h10' : (1 : ZMod 3) = 0 := h10
  exact absurd h10' (by decide)

/-- Erratum counterexample (`n = 6, T = -id`) against the literal paper formula
`H₂(X) ≅ ℤ^((m-1)m) ⊕ [gcd(m, n/m) Z_n]^m` (`main.tex:185, 942, 968`): here `m = 2` and
`H₂(X) ≃+ ℤ^2` is torsion-free, whereas the literal RHS has nonzero `3`-torsion elements. -/
theorem erratum_main_thm_counterexample_six :
    let T : AddAut (ZMod 6) := AddEquiv.neg (ZMod 6)
    let m := (oneSubHom T).range.index
    m = 2 ∧
      ¬ Nonempty (Quandle.SecondHomology (Quandle.AddAlexander (ZMod 6) T) ≃+
        (Fin ((m - 1) * m) → ℤ) ×
          (Fin m → ↥(AddSubgroup.zmultiples ((Nat.gcd m (6 / m) : ℕ) : ZMod 6)))) := by
  dsimp only
  have hm : (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index = 2 :=
    zmod6_neg_index
  refine ⟨hm, ?_⟩
  rintro ⟨e⟩
  have hgcd : Nat.gcd (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index
      (6 / (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index) = 1 := by
    rw [hm]; decide
  have h2mem : (2 : ZMod 6) ∈ AddSubgroup.zmultiples
      ((Nat.gcd (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index
        (6 / (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index) : ℕ) :
        ZMod 6) := by
    rw [hgcd, Nat.cast_one]
    exact ⟨2, by simp⟩
  let y :
      (Fin (((oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index - 1) *
        (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index) → ℤ) ×
      (Fin (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index →
        ↥(AddSubgroup.zmultiples
          ((Nat.gcd (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index
            (6 / (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index) : ℕ) :
            ZMod 6))) :=
    (0, fun _ ↦ ⟨2, h2mem⟩)
  have hy_ne : y ≠ 0 := by
    intro h0
    have h20 : (2 : ZMod 6) = 0 := congrArg (fun p ↦ (p.2 ⟨0, by rw [hm]; omega⟩).1) h0
    exact absurd h20 (by decide)
  have hy_tors : (3 : ℕ) • y = 0 := by
    ext i
    · rfl
    · change (3 : ℕ) • (2 : ZMod 6) = 0
      decide
  let equiv_true := secondHomology_addEquiv_prod_zmod (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))
  let z := equiv_true (e.symm y)
  have hz_ne : z ≠ 0 := fun hz0 ↦
    hy_ne (e.symm.injective ((equiv_true.injective (hz0.trans equiv_true.map_zero.symm)).trans
      e.symm.map_zero.symm))
  have hz_tors : (3 : ℕ) • z = 0 := by
    dsimp [z]
    rw [← map_nsmul, ← map_nsmul, hy_tors, map_zero, map_zero]
  have hz1 : z.1 = 0 := by
    ext i
    rw [Pi.zero_apply]
    have h3 : (3 : ℤ) * z.1 i = 0 := by
      have hi := congrFun (congrArg Prod.fst hz_tors) i
      change (3 : ℕ) • z.1 i = (0 : ℤ) at hi
      simpa [nsmul_eq_mul] using hi
    omega
  have hz2 : z.2 = 0 := by
    ext i
    have : Subsingleton (ZMod (Nat.gcd
        (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index
        (6 / (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index))) := by
      rw [hgcd]; infer_instance
    exact Subsingleton.elim _ _
  exact hz_ne (Prod.ext hz1 hz2)

/-- Erratum counterexample against unguarded Example 1 (`main.tex:976-977`):
for `n = 2` and `T = id`, `H₂(Al(ℤ/2ℤ, id)) ≃+ ℤ^2` is nontrivial. -/
theorem erratum_example_one_counterexample :
    Nontrivial (Quandle.SecondHomology (Quandle.AddAlexander (ZMod 2) (AddEquiv.refl (ZMod 2)))) :=
  by
  let T : AddAut (ZMod 2) := AddEquiv.refl (ZMod 2)
  have he := secondHomology_addEquiv_prod_zmod T
  have hm : (oneSubHom T).range.index = 2 := (oneSubHom_range_index_eq_card_iff T).mpr rfl
  have hpos : 0 < ((oneSubHom T).range.index - 1) * (oneSubHom T).range.index := by
    rw [hm]; norm_num
  have : Nonempty (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index)) :=
    ⟨⟨0, hpos⟩⟩
  have hne : ((fun _ ↦ (1 : ℤ), 0) :
      (Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ) ×
      (Fin (oneSubHom T).range.index →
        ZMod (Nat.gcd (oneSubHom T).range.index (2 / (oneSubHom T).range.index)))) ≠ 0 := by
    intro h0
    have h10 : (1 : ℤ) = 0 := congrFun (congrArg Prod.fst h0) ⟨0, hpos⟩
    omega
  have : Nontrivial
      ((Fin (((oneSubHom T).range.index - 1) * (oneSubHom T).range.index) → ℤ) ×
        (Fin (oneSubHom T).range.index →
          ZMod (Nat.gcd (oneSubHom T).range.index (2 / (oneSubHom T).range.index)))) :=
    ⟨⟨_, 0, hne⟩⟩
  exact he.symm.injective.nontrivial

/-- Erratum counterexample against unguarded Example 2 (`main.tex:978-980`, `T = id` branch):
for `n = 6` and `T = id`, `1 - T` is not bijective, yet `m = 6 ∉ {2, 3}` and `H₂` is nontrivial. -/
theorem erratum_example_two_counterexample_id :
    let T : AddAut (ZMod 6) := AddEquiv.refl (ZMod 6)
    ¬ Function.Bijective (oneSubHom T) ∧
      (oneSubHom T).range.index ≠ 2 ∧
      (oneSubHom T).range.index ≠ 3 ∧
      Nontrivial (Quandle.SecondHomology (Quandle.AddAlexander (ZMod 6) T)) := by
  dsimp only
  have hm : (oneSubHom (AddEquiv.refl (ZMod 6))).range.index = 6 :=
    (oneSubHom_range_index_eq_card_iff (AddEquiv.refl (ZMod 6))).mpr rfl
  have hnb : ¬ Function.Bijective (oneSubHom (AddEquiv.refl (ZMod 6))) := by
    rw [← oneSubHom_range_index_eq_one_iff, hm]
    omega
  refine ⟨hnb, by omega, by omega, ?_⟩
  have he := secondHomology_addEquiv_prod_zmod (AddEquiv.refl (ZMod 6))
  have hpos : 0 < ((oneSubHom (AddEquiv.refl (ZMod 6))).range.index - 1) *
      (oneSubHom (AddEquiv.refl (ZMod 6))).range.index := by
    rw [hm]; norm_num
  have hne : ((fun _ ↦ (1 : ℤ), 0) :
      (Fin (((oneSubHom (AddEquiv.refl (ZMod 6))).range.index - 1) *
        (oneSubHom (AddEquiv.refl (ZMod 6))).range.index) → ℤ) ×
      (Fin (oneSubHom (AddEquiv.refl (ZMod 6))).range.index →
        ZMod (Nat.gcd (oneSubHom (AddEquiv.refl (ZMod 6))).range.index
          (6 / (oneSubHom (AddEquiv.refl (ZMod 6))).range.index)))) ≠ 0 := by
    intro h0
    have h10 : (1 : ℤ) = 0 := congrFun (congrArg Prod.fst h0) ⟨0, hpos⟩
    omega
  have : Nontrivial
      ((Fin (((oneSubHom (AddEquiv.refl (ZMod 6))).range.index - 1) *
        (oneSubHom (AddEquiv.refl (ZMod 6))).range.index) → ℤ) ×
      (Fin (oneSubHom (AddEquiv.refl (ZMod 6))).range.index →
        ZMod (Nat.gcd (oneSubHom (AddEquiv.refl (ZMod 6))).range.index
          (6 / (oneSubHom (AddEquiv.refl (ZMod 6))).range.index)))) :=
    ⟨⟨_, 0, hne⟩⟩
  exact he.symm.injective.nontrivial

/-- Erratum counterexample against Example 2 (`main.tex:978-980`, `T ≠ id` branch):
for `n = 6` and `T = -id`, `T ≠ id`, `1 - T` is not bijective, `m = 2`, yet `H₂ ≃+ ℤ^2` is
infinite (refuting `H₂ = {0}`). -/
theorem erratum_example_two_counterexample_neg :
    let T : AddAut (ZMod 6) := AddEquiv.neg (ZMod 6)
    T ≠ AddEquiv.refl (ZMod 6) ∧ ¬ Function.Bijective (oneSubHom T) ∧
      (oneSubHom T).range.index = 2 ∧
      Infinite (Quandle.SecondHomology (Quandle.AddAlexander (ZMod 6) T)) := by
  dsimp only
  have hm : (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index = 2 :=
    zmod6_neg_index
  have hT : (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6)) ≠ AddEquiv.refl (ZMod 6) := by
    intro h1
    have h11 : (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6)) (1 : ZMod 6) = (1 : ZMod 6) :=
      congrArg (fun f : AddAut (ZMod 6) ↦ f 1) h1
    exact absurd h11 (by decide)
  have hnb : ¬ Function.Bijective (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))) := by
    rw [← oneSubHom_range_index_eq_one_iff, hm]
    omega
  refine ⟨hT, hnb, hm, ?_⟩
  have he := secondHomology_addEquiv_prod_zmod (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))
  have hpos : 0 < ((oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index - 1) *
      (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index := by
    rw [hm]; norm_num
  have : Nonempty (Fin (((oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index - 1) *
      (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index)) :=
    ⟨⟨0, hpos⟩⟩
  have : Infinite
      (Fin (((oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index - 1) *
        (oneSubHom (AddEquiv.neg (ZMod 6) : AddAut (ZMod 6))).range.index) → ℤ) :=
    Pi.infinite_of_right
  exact (Equiv.infinite_iff he.toEquiv).mpr inferInstance

/-- Erratum counterexample against unguarded Example 3 (`main.tex:981-983`):
for `n = 4` and `T = id`, `1 - T` is not bijective, yet `m = 4 ≠ 2`. -/
theorem erratum_example_three_counterexample :
    let T : AddAut (ZMod 4) := AddEquiv.refl (ZMod 4)
    ¬ Function.Bijective (oneSubHom T) ∧ (oneSubHom T).range.index ≠ 2 := by
  dsimp only
  have hm : (oneSubHom (AddEquiv.refl (ZMod 4))).range.index = 4 :=
    (oneSubHom_range_index_eq_card_iff (AddEquiv.refl (ZMod 4))).mpr rfl
  have hnb : ¬ Function.Bijective (oneSubHom (AddEquiv.refl (ZMod 4))) := by
    rw [← oneSubHom_range_index_eq_one_iff, hm]
    omega
  exact ⟨hnb, by omega⟩

end ErrataCounterexamples

end Papers.arxiv_2510_00830

end
