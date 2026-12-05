module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15628.Type2AndMethodA
public import Papers.arxiv_2508_15628.Type4AndMethodC

import Mathlib.Data.PNat.Basic

/-!
# Graded Isomorphism to Type-1 Superalgebras and Open Classification Conjecture

This module formalizes Section 3.5 ("A theorem and a conjecture", lines 773–796) of Alan Guimarães,
*Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey*
(`arXiv:2508.15628`), all proved under standard Lean axioms:

1. **Method A superalgebras are graded-isomorphic to type-1 superalgebras**: for any Method A
   automorphism $\varphi = \mathrm{methodAAut}$, conjugating by the unipotent shear automorphism
   $\Phi_A(e_i) = e_i$ ($i \in I$), $\Phi_A(e_j) = e_j + \frac{1}{2} d_j$ ($j \in I^c$) turns
   $\varphi$ into the diagonal type-1 automorphism $\psi_A$ with $\psi_A(e_i) = e_i$
   ($i \in I^+$) and $\psi_A(e_i) = -e_i$ ($i \in I^- \cup I^c$), yielding a graded isomorphism
   $E_\varphi \simeqₐᵍ[F] E_{\psi_A}$ (`methodAAut_gradedAlgEquiv_type1`).
2. **Method B superalgebras are graded-isomorphic to type-1 superalgebras**: for any Method B
   automorphism $\varphi = \mathrm{methodBAut}$, conjugating by the unipotent shear automorphism
   $\Phi_B(e_n) = e_n$ ($n \le k + t$),
   $\Phi_B(e_n) = e_n + \frac{\lambda_n}{2} e_1 \cdots e_{k+t} e_n$ ($n > k + t$) turns
   $\varphi$ into the diagonal type-1 automorphism $\psi_B = \mathrm{type1Aut}\;(\|\cdot\|_k)$
   inducing $E_k$, yielding a graded isomorphism $E_\varphi \simeqₐᵍ[F] E_{\psi_B}$
   (`methodBAut_gradedAlgEquiv_type1`, `methodBAut_gradedAlgEquiv_gradingEk`).
3. **Method C superalgebras are graded-isomorphic to type-1 superalgebras**: for the Method C
   automorphism $\varphi = \mathrm{methodCAut}$, conjugating by the unipotent shear automorphism
   $\Phi_C(e_i) = e_i - \frac{\epsilon_i}{2} w_i$ turns $\varphi$ into the diagonal type-1
   automorphism $\psi_C(e_i) = \epsilon_i e_i$, yielding a graded isomorphism
   $E_\varphi \simeqₐᵍ[F] E_{\psi_C}$ (`methodCAut_gradedAlgEquiv_type1`).
4. **Unified Theorem and Open Conjecture (Section 3.5, lines 778–795)**:
   `IsConstructedByMethodABC` and `theorem_methodABC_gradedAlgEquiv_type1` formalize the
   main theorem of Section 3.5 across Methods A, B, and C;
   `grassmannGradingConjecture_iff_basis` and `theorem_methodABC_satisfies_conjecture` connect
   the open conjecture on lines 791–793 to `Superalgebra.GrassmannHomogeneousGradingConjecture`.

## Main declarations

- `Papers.arxiv_2508_15628.methodAShearGenMap`,
  `Papers.arxiv_2508_15628.methodAShearEnd`,
  `Papers.arxiv_2508_15628.methodAShearAut`,
  `Papers.arxiv_2508_15628.methodAAut_gradedAlgEquiv_type1`: unipotent shear conjugation for
  Method A and graded isomorphism to a type-1 superalgebra.
- `Papers.arxiv_2508_15628.methodBShearGenMap`,
  `Papers.arxiv_2508_15628.methodBShearEnd`,
  `Papers.arxiv_2508_15628.methodBShearAut`,
  `Papers.arxiv_2508_15628.methodBAut_gradedAlgEquiv_type1`,
  `Papers.arxiv_2508_15628.methodBAut_gradedAlgEquiv_gradingEk`: unipotent shear conjugation for
  Method B and graded isomorphism to $E_k$.
- `Papers.arxiv_2508_15628.methodCShearGenMap`,
  `Papers.arxiv_2508_15628.methodCShearEnd`,
  `Papers.arxiv_2508_15628.methodCShearAut`,
  `Papers.arxiv_2508_15628.methodCAut_gradedAlgEquiv_type1`: unipotent shear conjugation for
  Method C and graded isomorphism to a type-1 superalgebra.
- `Papers.arxiv_2508_15628.IsConstructedByMethodABC`,
  `Papers.arxiv_2508_15628.theorem_methodABC_gradedAlgEquiv_type1`,
  `Papers.arxiv_2508_15628.grassmannGradingConjecture_iff_basis`,
  `Papers.arxiv_2508_15628.theorem_methodABC_satisfies_conjecture`: unified Section 3.5
  theorem and connection to the open Grassmann homogeneous grading conjecture.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.5, Theorem 15 (lines 778–783): every automorphism constructed by Method A, Method B, or
  Method C induces a superalgebra graded-isomorphic to that of an automorphism of type 1 —
  `methodAAut_gradedAlgEquiv_type1`, `methodBAut_gradedAlgEquiv_type1`,
  `methodCAut_gradedAlgEquiv_type1`, `IsConstructedByMethodABC`,
  `theorem_methodABC_gradedAlgEquiv_type1`.
- Section 3.5, Conjecture 1 (lines 791–795): every $\mathbb{Z}_2$-grading of $E$ is
  $\mathbb{Z}_2$-graded isomorphic to a homogeneous $\mathbb{Z}_2$-grading of $E$ —
  `grassmannGradingConjecture_iff_basis`, `theorem_methodABC_satisfies_conjecture`.
-/

public section

open scoped GradedAlgebra

namespace Papers.arxiv_2508_15628

/-- Existence of an involutive type-1 automorphism `ψ` whose induced $\mathbb{Z}_2$-grading is
graded-isomorphic to that of an involutive automorphism `φ`. -/
abbrev HasGradedIsoToType1 {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (hchar : ringChar F ≠ 2) (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L)
    (hφ : ∀ x, φ (φ x) = x) : Prop :=
  let _ := gradedAlgebraInducedZ2Grading hchar hφ
  ∃ ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L,
    ∃ hψ : ∀ x, ψ (ψ x) = x,
      let _ := gradedAlgebraInducedZ2Grading hchar hψ
      IsType1 ψ ∧ Nonempty (inducedZ2Grading φ ≃ₐᵍ[F] inducedZ2Grading ψ)

/-! ### 1. Method A superalgebras are graded-isomorphic to type-1 superalgebras -/

section MethodAType1

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Generator map for the unipotent shear automorphism $\Phi_A(c)$ associated to Method A,
sending $e_i \mapsto e_i$ ($i \in I$) and $e_j \mapsto e_j + c d_j$ ($j \in I^c$). -/
@[expose] noncomputable def methodAShearGenMap (b : Module.Basis ℕ+ F L) (I : Set ℕ+)
    (d : ℕ+ → ExteriorAlgebra F L) (c : F) (i : ℕ+) : ExteriorAlgebra F L := by
  classical
  exact if i ∈ I then grassmannGen b i else grassmannGen b i + c • d i

/-- Definitional unfolding of `methodAShearGenMap`. -/
theorem methodAShearGenMap_def (b : Module.Basis ℕ+ F L) (I : Set ℕ+)
    (d : ℕ+ → ExteriorAlgebra F L) (c : F) (i : ℕ+) :
    methodAShearGenMap b I d c i =
      let _ := Classical.decPred (· ∈ I)
      if i ∈ I then grassmannGen b i else grassmannGen b i + c • d i := by
  classical
  rfl

private lemma methodAShearGenMap_of_mem (b : Module.Basis ℕ+ F L) {I : Set ℕ+}
    (d : ℕ+ → ExteriorAlgebra F L) (c : F) {i : ℕ+} (hi : i ∈ I) :
    methodAShearGenMap b I d c i = grassmannGen b i := by
  classical
  rw [methodAShearGenMap_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma methodAShearGenMap_of_mem_compl (b : Module.Basis ℕ+ F L) {I : Set ℕ+}
    (d : ℕ+ → ExteriorAlgebra F L) (c : F) {j : ℕ+} (hj : j ∈ Iᶜ) :
    methodAShearGenMap b I d c j = grassmannGen b j + c • d j := by
  classical
  rw [methodAShearGenMap_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hj

private def antiCommSubmodule (y : ExteriorAlgebra F L) : Submodule F (ExteriorAlgebra F L) where
  carrier := {x | x * y + y * x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b) * y + y * (a + b) = 0
    calc
      (a + b) * y + y * (a + b) = (a * y + y * a) + (b * y + y * b) := by
        rw [add_mul, mul_add]
        abel
      _ = 0 := by rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change (c • a) * y + y * (c • a) = 0
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, ha, smul_zero]

private lemma list_prod_comm_or_antiComm {R : Type*} [Ring R] (y : R) (l : List R)
    (hl : ∀ u ∈ l, u * y + y * u = 0) :
    (Even l.length → l.prod * y = y * l.prod) ∧
      (Odd l.length → l.prod * y + y * l.prod = 0) := by
  induction l with
  | nil =>
    exact ⟨fun _ ↦ by simp, fun h ↦ by simp at h⟩
  | cons a t ih =>
    have ha : a * y = -(y * a) := eq_neg_of_add_eq_zero_left (hl a List.mem_cons_self)
    have iht := ih fun u hu ↦ hl u (List.mem_cons_of_mem a hu)
    rw [List.length_cons, List.prod_cons, Nat.even_add_one, Nat.odd_add_one]
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have ht_odd : Odd t.length := Nat.not_even_iff_odd.mp hev
      have hty : t.prod * y = -(y * t.prod) := eq_neg_of_add_eq_zero_left (iht.2 ht_odd)
      calc
        (a * t.prod) * y = a * (t.prod * y) := mul_assoc a t.prod y
        _ = a * -(y * t.prod) := by rw [hty]
        _ = -(a * y) * t.prod := by rw [mul_neg, ← mul_assoc, neg_mul]
        _ = y * (a * t.prod) := by rw [ha, neg_neg, mul_assoc]
    · have ht_ev : Even t.length := Nat.not_odd_iff_even.mp hodd
      calc
        (a * t.prod) * y + y * (a * t.prod)
            = a * (t.prod * y) + (y * a) * t.prod := by rw [mul_assoc, mul_assoc]
        _ = a * (y * t.prod) + (y * a) * t.prod := by rw [iht.1 ht_ev]
        _ = (a * y + y * a) * t.prod := by rw [← mul_assoc, add_mul]
        _ = 0 := by rw [hl a List.mem_cons_self, zero_mul]

private lemma odd_mul_odd_antiComm (b : Module.Basis ℕ+ F L)
    {x y : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 1)
    (hy : y ∈ canonicalGrassmannGrading F L 1) :
    x * y + y * x = 0 := by
  have hy_anti : ∀ g : ℕ+, y * grassmannGen b g + grassmannGen b g * y = 0 := by
    intro g
    change y ∈ antiCommSubmodule (grassmannGen b g)
    rw [canonicalGrassmannGrading_one_eq_span b] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, ht_odd, rfl⟩ := hz
      change b.ExteriorAlgebra t * grassmannGen b g + grassmannGen b g * b.ExteriorAlgebra t = 0
      rw [← monomialBasis_def, monomialBasis_eq_prod_sort]
      refine (list_prod_comm_or_antiComm (grassmannGen b g) _ fun u hu ↦ ?_).2 ?_
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
        exact grassmannGen_mul_add b k g
      · simpa [Finset.length_sort] using ht_odd
    | zero => simp
    | add z₁ z₂ _ _ ih₁ ih₂ => exact (antiCommSubmodule (grassmannGen b g)).add_mem ih₁ ih₂
    | smul c z _ ih => exact (antiCommSubmodule (grassmannGen b g)).smul_mem c ih
  change x ∈ antiCommSubmodule y
  rw [canonicalGrassmannGrading_one_eq_span b] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs_odd, rfl⟩ := hz
    change b.ExteriorAlgebra s * y + y * b.ExteriorAlgebra s = 0
    rw [← monomialBasis_def, monomialBasis_eq_prod_sort]
    refine (list_prod_comm_or_antiComm y _ fun u hu ↦ ?_).2 ?_
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
      have hgk := hy_anti k
      rwa [add_comm] at hgk
    · simpa [Finset.length_sort] using hs_odd
  | zero => simp
  | add z₁ z₂ _ _ ih₁ ih₂ => exact (antiCommSubmodule y).add_mem ih₁ ih₂
  | smul c z _ ih => exact (antiCommSubmodule y).smul_mem c ih

private lemma methodAShearGenMap_mem_canonical_one (b : Module.Basis ℕ+ F L) {I : Set ℕ+}
    (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (c : F) (i : ℕ+) :
    methodAShearGenMap b I d c i ∈ canonicalGrassmannGrading F L 1 := by
  by_cases hi : i ∈ I
  · rw [methodAShearGenMap_of_mem b d c hi]
    exact grassmannGen_mem_canonical_one b i
  · rw [methodAShearGenMap_of_mem_compl b d c hi]
    exact add_mem (grassmannGen_mem_canonical_one b i)
      (Submodule.smul_mem _ c (hd_odd i hi))

private lemma methodAShearGenMap_antiComm (b : Module.Basis ℕ+ F L) {I : Set ℕ+}
    (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (c : F) (i j : ℕ+) :
    methodAShearGenMap b I d c i * methodAShearGenMap b I d c j +
      methodAShearGenMap b I d c j * methodAShearGenMap b I d c i = 0 :=
  odd_mul_odd_antiComm b
    (methodAShearGenMap_mem_canonical_one b d hd_odd c i)
    (methodAShearGenMap_mem_canonical_one b d hd_odd c j)

/-- The `F`-algebra endomorphism induced by `methodAShearGenMap`. -/
noncomputable def methodAShearEnd (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {I : Set ℕ+} (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (c : F) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (methodAShearGenMap b I d c)
    (methodAShearGenMap_antiComm b d hd_odd c)

private lemma methodAShearEnd_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {I : Set ℕ+} (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (c : F) (i : ℕ+) :
    methodAShearEnd hchar b d hd_odd c (grassmannGen b i) = methodAShearGenMap b I d c i :=
  endomorphismOfAntiComm_grassmannGen hchar b _ _ i

private lemma methodAShearEnd_fixes_admissible (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ineg : Set ℕ+} (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (c : F)
    {x : ExteriorAlgebra F L} (hx : x ∈ methodAAdmissibleSubmodule b I Ineg) :
    methodAShearEnd hchar b d hd_odd c x = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hsI, _, rfl⟩ := hz
    rw [monomialBasis_eq_prod_sort, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [Function.comp_apply, methodAShearEnd_grassmannGen]
    exact methodAShearGenMap_of_mem b d c (hsI ((Finset.mem_sort (· ≤ ·)).mp hi))
  | zero => exact map_zero _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | smul r x _ ih => rw [map_smul, ih]

private lemma methodAShearEnd_comp_neg (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {I Ineg : Set ℕ+} (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) (c : F)
    (x : ExteriorAlgebra F L) :
    methodAShearEnd hchar b d hd_odd c (methodAShearEnd hchar b d hd_odd (-c) x) = x := by
  have hcomp :
      (methodAShearEnd hchar b d hd_odd c).comp (methodAShearEnd hchar b d hd_odd (-c)) =
        AlgHom.id F (ExteriorAlgebra F L) := by
    refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def,
      methodAShearEnd_grassmannGen]
    by_cases hi : i ∈ I
    · rw [methodAShearGenMap_of_mem b d (-c) hi, methodAShearEnd_grassmannGen,
        methodAShearGenMap_of_mem b d c hi]
    · rw [methodAShearGenMap_of_mem_compl b d (-c) hi, map_add, map_smul,
        methodAShearEnd_grassmannGen, methodAShearGenMap_of_mem_compl b d c hi,
        methodAShearEnd_fixes_admissible hchar b d hd_odd c (hd_adm i hi),
        neg_smul, add_assoc, add_neg_cancel, add_zero]
  exact AlgHom.congr_fun hcomp x

/-- The unipotent shear automorphism $\Phi_A(c)$ of `ExteriorAlgebra F L` associated to Method A. -/
noncomputable def methodAShearAut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {I Ineg : Set ℕ+} (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) (c : F) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  AlgEquiv.ofAlgHom (methodAShearEnd hchar b d hd_odd c)
    (methodAShearEnd hchar b d hd_odd (-c))
    (AlgHom.ext (methodAShearEnd_comp_neg hchar b d hd_odd hd_adm c))
    (AlgHom.ext fun x ↦ by
      simpa using methodAShearEnd_comp_neg hchar b d hd_odd hd_adm (-c) x)

/-- For any automorphism $\varphi$ constructed by **Method A**, there exists an involutive
automorphism $\psi$ of type 1 such that $E_\varphi$ and $E_\psi$ are graded-isomorphic
superalgebras (`arXiv:2508.15628`, Section 3.5, lines 778–780). -/
theorem methodAAut_gradedAlgEquiv_type1 (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) :
    HasGradedIsoToType1 hchar (methodAAut hchar b hunion hdisj d hd_odd hd_adm)
      (methodAAut_involutive hchar b hunion hdisj d hd_odd hd_adm) := by
  classical
  let φ := methodAAut hchar b hunion hdisj d hd_odd hd_adm
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  let degA : ℕ+ → ZMod 2 := fun i ↦ if i ∈ Ipos then 0 else 1
  let ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L := type1Aut hchar b degA
  let Φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
    methodAShearAut hchar b d hd_odd hd_adm (2 : F)⁻¹
  have hψ_admissible : ∀ {x : ExteriorAlgebra F L},
      x ∈ methodAAdmissibleSubmodule b I Ineg → ψ x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, hsI, hev, rfl⟩ := hz
      rw [type1Aut_monomialBasis]
      have hdeg_eq : monomialDeg degA s = ((s.filter (· ∈ Ineg)).card : ZMod 2) := by
        rw [monomialDeg_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiI : i ∈ Ipos ∪ Ineg := hunion ▸ hsI hi
        by_cases hp : i ∈ Ipos
        · have hnot : i ∉ Ineg := Set.disjoint_left.mp hdisj hp
          simp [degA, hp, hnot]
        · have hn : i ∈ Ineg := (Set.mem_union _ _ _).mp hiI |>.resolve_left hp
          simp [degA, hp, hn]
      have hdeg0 : monomialDeg degA s = 0 := by
        rw [hdeg_eq, ZMod.natCast_eq_zero_iff]
        exact even_iff_two_dvd.mp hev
      exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg0 h
    | zero => exact map_zero _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
    | smul r x _ ih => rw [map_smul, ih]
  have hconj : ∀ x : ExteriorAlgebra F L, ψ (Φ x) = Φ (φ x) := by
    have hcomp : ψ.toAlgHom.comp Φ.toAlgHom = Φ.toAlgHom.comp φ.toAlgHom := by
      refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def]
      change ψ (methodAShearEnd hchar b d hd_odd (2 : F)⁻¹ (grassmannGen b i)) =
        methodAShearEnd hchar b d hd_odd (2 : F)⁻¹ (φ (grassmannGen b i))
      rw [methodAShearEnd_grassmannGen, methodAAut_grassmannGen]
      by_cases hp : i ∈ Ipos
      · have hiI : i ∈ I := hunion ▸ Set.mem_union_left Ineg hp
        rw [methodAShearGenMap_of_mem b d _ hiI, methodAGenMap_of_mem_pos b d hp,
          methodAShearEnd_grassmannGen, methodAShearGenMap_of_mem b d _ hiI,
          type1Aut_grassmannGen]
        simp [degA, hp]
      · by_cases hn : i ∈ Ineg
        · have hiI : i ∈ I := hunion ▸ Set.mem_union_right Ipos hn
          rw [methodAShearGenMap_of_mem b d _ hiI, methodAGenMap_of_mem_neg b hdisj d hn,
            map_neg, methodAShearEnd_grassmannGen, methodAShearGenMap_of_mem b d _ hiI,
            type1Aut_grassmannGen]
          simp [degA, hp]
        · have hj : i ∈ Iᶜ := by
            rw [← hunion]
            exact not_or.mpr ⟨hp, hn⟩
          rw [methodAShearGenMap_of_mem_compl b d _ hj,
            methodAGenMap_of_mem_compl b hunion d hj, map_add, map_smul, map_add, map_neg,
            methodAShearEnd_grassmannGen, methodAShearGenMap_of_mem_compl b d _ hj,
            methodAShearEnd_fixes_admissible hchar b d hd_odd _ (hd_adm i hj),
            hψ_admissible (hd_adm i hj), type1Aut_grassmannGen]
          have hdeg1 : degA i ≠ 0 := by simp [degA, hp]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg1]
          have hcoeff : -(2 : F)⁻¹ + (1 : F) = (2 : F)⁻¹ := by
            field_simp
            ring
          calc
            -grassmannGen b i + (2 : F)⁻¹ • d i
                = -grassmannGen b i + (-(2 : F)⁻¹ + (1 : F)) • d i := by rw [hcoeff]
            _ = -(grassmannGen b i + (2 : F)⁻¹ • d i) + d i := by
                  rw [add_smul, neg_smul, one_smul, neg_add, ← add_assoc]
    exact AlgHom.congr_fun hcomp
  exact ⟨ψ, type1Aut_involutive hchar b degA, type1Aut_isType1 hchar b degA,
    ⟨gradedAlgEquivOfConj hchar
      (methodAAut_involutive hchar b hunion hdisj d hd_odd hd_adm)
      (type1Aut_involutive hchar b degA) Φ hconj⟩⟩

end MethodAType1

/-! ### 2. Method B superalgebras are graded-isomorphic to type-1 superalgebras -/

section MethodBType1

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Generator map for the unipotent shear automorphism $\Phi_B(c)$ associated to Method B,
fixing $e_n$ for $n \le k + t$ and sending
$e_n \mapsto e_n + c \lambda_n e_1 \cdots e_{k+t} e_n$ for $n > k + t$. -/
@[expose] noncomputable def methodBShearGenMap (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F)
    (c : F) (n : ℕ+) : ExteriorAlgebra F L :=
  if (n : ℕ) ≤ k + t then grassmannGen b n
  else grassmannGen b n + (c * lam n) • (methodBPrefix b k t * grassmannGen b n)

/-- Definitional unfolding of `methodBShearGenMap`. -/
theorem methodBShearGenMap_def (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F)
    (c : F) (n : ℕ+) :
    methodBShearGenMap b k t lam c n =
      if (n : ℕ) ≤ k + t then grassmannGen b n
      else grassmannGen b n + (c * lam n) • (methodBPrefix b k t * grassmannGen b n) := rfl

private lemma methodBShearGenMap_of_le (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F)
    (c : F) {n : ℕ+} (hn : (n : ℕ) ≤ k + t) :
    methodBShearGenMap b k t lam c n = grassmannGen b n :=
  ite_eq_left_iff.mpr fun h ↦ absurd hn h

private lemma methodBShearGenMap_of_gt (b : Module.Basis ℕ+ F L) (k t : ℕ) (lam : ℕ+ → F)
    (c : F) {n : ℕ+} (hn : k + t < (n : ℕ)) :
    methodBShearGenMap b k t lam c n =
      grassmannGen b n + (c * lam n) • (methodBPrefix b k t * grassmannGen b n) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)

private lemma methodBShearGenMap_antiComm (b : Module.Basis ℕ+ F L) {k t : ℕ} (ht : Odd t)
    (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) (i j : ℕ+) :
    methodBShearGenMap b k t lam c i * methodBShearGenMap b k t lam c j +
      methodBShearGenMap b k t lam c j * methodBShearGenMap b k t lam c i = 0 := by
  have hkt_pos : 0 < k + t := by obtain ⟨r, rfl⟩ := ht; omega
  have hp_sq : methodBPrefix b k t * methodBPrefix b k t = 0 :=
    orderedGenProd_mul_self b hkt_pos
  have hle_gt : ∀ a d : ℕ+, (a : ℕ) ≤ k + t → k + t < (d : ℕ) →
      grassmannGen b a *
          (grassmannGen b d + (c * lam d) • (methodBPrefix b k t * grassmannGen b d)) +
        (grassmannGen b d + (c * lam d) • (methodBPrefix b k t * grassmannGen b d)) *
          grassmannGen b a = 0 := by
    intro a d ha hd
    have h1 : grassmannGen b a * (methodBPrefix b k t * grassmannGen b d) = 0 := by
      rw [← mul_assoc, methodBPrefix_def, grassmannGen_mul_orderedGenProd_eq_zero b ha, zero_mul]
    have h2 : (methodBPrefix b k t * grassmannGen b d) * grassmannGen b a = 0 := by
      rw [mul_assoc, grassmannGen_mul_eq_neg_mul b d a, mul_neg, ← mul_assoc, methodBPrefix_def,
        orderedGenProd_mul_grassmannGen_eq_zero b ha, zero_mul, neg_zero]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, smul_zero, add_zero, add_zero,
      grassmannGen_mul_add]
  by_cases hi : (i : ℕ) ≤ k + t
  · rw [methodBShearGenMap_of_le b k t lam c hi]
    by_cases hj : (j : ℕ) ≤ k + t
    · rw [methodBShearGenMap_of_le b k t lam c hj, grassmannGen_mul_add]
    · rw [methodBShearGenMap_of_gt b k t lam c (not_le.mp hj)]
      exact hle_gt i j hi (not_le.mp hj)
  · by_cases hj : (j : ℕ) ≤ k + t
    · rw [methodBShearGenMap_of_gt b k t lam c (not_le.mp hi),
        methodBShearGenMap_of_le b k t lam c hj, add_comm]
      exact hle_gt j i hj (not_le.mp hi)
    · have higt : k + t < (i : ℕ) := not_le.mp hi
      have hjgt : k + t < (j : ℕ) := not_le.mp hj
      rw [methodBShearGenMap_of_gt b k t lam c higt, methodBShearGenMap_of_gt b k t lam c hjgt]
      let p := methodBPrefix b k t
      let ei := grassmannGen b i
      let ej := grassmannGen b j
      have hpp : (p * ei) * (p * ej) = 0 := by
        calc
          (p * ei) * (p * ej) = p * (ei * p) * ej := by simp only [mul_assoc]
          _ = p * ((-1 : F) ^ (k + t) • (p * ei)) * ej := by
                dsimp only [p]
                rw [methodBPrefix_def, grassmannGen_mul_orderedGenProd b i (k + t)]
          _ = (-1 : F) ^ (k + t) • ((p * p) * ei * ej) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = 0 := by rw [hp_sq, zero_mul, zero_mul, smul_zero]
      have hpp' : (p * ej) * (p * ei) = 0 := by
        calc
          (p * ej) * (p * ei) = p * (ej * p) * ei := by simp only [mul_assoc]
          _ = p * ((-1 : F) ^ (k + t) • (p * ej)) * ei := by
                dsimp only [p]
                rw [methodBPrefix_def, grassmannGen_mul_orderedGenProd b j (k + t)]
          _ = (-1 : F) ^ (k + t) • ((p * p) * ej * ei) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = 0 := by rw [hp_sq, zero_mul, zero_mul, smul_zero]
      have hcross1 : ei * (p * ej) = (-1 : F) ^ (k + t) • (p * (ei * ej)) := by
        dsimp only [p, ei, ej]
        rw [← mul_assoc, methodBPrefix_def, grassmannGen_mul_orderedGenProd b i (k + t),
          smul_mul_assoc, mul_assoc]
      have hcross2 : ej * (p * ei) = -((-1 : F) ^ (k + t) • (p * (ei * ej))) := by
        dsimp only [p, ei, ej]
        rw [← mul_assoc, methodBPrefix_def, grassmannGen_mul_orderedGenProd b j (k + t),
          smul_mul_assoc, mul_assoc, grassmannGen_mul_eq_neg_mul b j i, mul_neg, smul_neg]
      have hcross3 : (p * ej) * ei = -(p * (ei * ej)) := by
        rw [mul_assoc, grassmannGen_mul_eq_neg_mul b j i, mul_neg]
      have hexpand :
          (ei + (c * lam i) • (p * ei)) * (ej + (c * lam j) • (p * ej)) +
            (ej + (c * lam j) • (p * ej)) * (ei + (c * lam i) • (p * ei)) =
          (ei * ej + ej * ei) +
            (c * (1 - (-1 : F) ^ (k + t)) * (lam i - lam j)) • (p * (ei * ej)) := by
        rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
          smul_mul_smul_comm, smul_mul_smul_comm, hpp, hpp', smul_zero, smul_zero,
          add_zero, add_zero, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          hcross1, hcross2, hcross3, mul_assoc p ei ej]
        module
      rw [hexpand, grassmannGen_mul_add, zero_add]
      rcases hconst with hk | hc
      · have hev : Even (k + t) := hk.add_odd ht
        rw [hev.neg_one_pow, sub_self, mul_zero, zero_mul, zero_smul]
      · rw [hc i j higt hjgt, sub_self, mul_zero, zero_smul]

/-- The `F`-algebra endomorphism induced by `methodBShearGenMap`. -/
noncomputable def methodBShearEnd (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) : ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (methodBShearGenMap b k t lam c)
    (methodBShearGenMap_antiComm b ht lam hconst c)

private lemma methodBShearEnd_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) (n : ℕ+) :
    methodBShearEnd hchar b ht lam hconst c (grassmannGen b n) =
      methodBShearGenMap b k t lam c n :=
  endomorphismOfAntiComm_grassmannGen hchar b _ _ n

private lemma methodBShearEnd_fixes_prefix (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) :
    methodBShearEnd hchar b ht lam hconst c (methodBPrefix b k t) = methodBPrefix b k t := by
  have hpref : ∀ r : ℕ, r ≤ k + t →
      methodBShearEnd hchar b ht lam hconst c (orderedGenProd b r) = orderedGenProd b r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      let idx : ℕ+ := ⟨r + 1, Nat.succ_pos _⟩
      rw [orderedGenProd_succ, map_mul, ih (Nat.le_of_succ_le hr)]
      change orderedGenProd b r *
          methodBShearEnd hchar b ht lam hconst c (grassmannGen b idx) =
        orderedGenProd b r * grassmannGen b idx
      rw [methodBShearEnd_grassmannGen, methodBShearGenMap_of_le b k t lam c (n := idx) hr]
  rw [methodBPrefix_def, hpref (k + t) (le_refl _)]

private lemma methodBShearEnd_fixes_prefix_mul (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) {n : ℕ+} (hn : k + t < (n : ℕ)) :
    methodBShearEnd hchar b ht lam hconst c (methodBPrefix b k t * grassmannGen b n) =
      methodBPrefix b k t * grassmannGen b n := by
  have hkt_pos : 0 < k + t := by obtain ⟨r, rfl⟩ := ht; omega
  have hp_sq : methodBPrefix b k t * methodBPrefix b k t = 0 :=
    orderedGenProd_mul_self b hkt_pos
  rw [map_mul, methodBShearEnd_fixes_prefix hchar b ht lam hconst c,
    methodBShearEnd_grassmannGen, methodBShearGenMap_of_gt b k t lam c hn,
    mul_add, mul_smul_comm, ← mul_assoc, hp_sq, zero_mul, smul_zero, add_zero]

private lemma methodBShearEnd_comp_neg (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) (x : ExteriorAlgebra F L) :
    methodBShearEnd hchar b ht lam hconst c
        (methodBShearEnd hchar b ht lam hconst (-c) x) = x := by
  have hcomp :
      (methodBShearEnd hchar b ht lam hconst c).comp
          (methodBShearEnd hchar b ht lam hconst (-c)) =
        AlgHom.id F (ExteriorAlgebra F L) := by
    refine ExteriorAlgebra.hom_ext_basis b fun n ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def, methodBShearEnd_grassmannGen]
    by_cases hn : (n : ℕ) ≤ k + t
    · rw [methodBShearGenMap_of_le b k t lam (-c) hn, methodBShearEnd_grassmannGen,
        methodBShearGenMap_of_le b k t lam c hn]
    · have hgt : k + t < (n : ℕ) := not_le.mp hn
      rw [methodBShearGenMap_of_gt b k t lam (-c) hgt, map_add, map_smul,
        methodBShearEnd_grassmannGen, methodBShearGenMap_of_gt b k t lam c hgt,
        methodBShearEnd_fixes_prefix_mul hchar b ht lam hconst c hgt,
        neg_mul, neg_smul, add_assoc, add_neg_cancel, add_zero]
  exact AlgHom.congr_fun hcomp x

/-- The unipotent shear automorphism $\Phi_B(c)$ of `ExteriorAlgebra F L` associated to Method B. -/
noncomputable def methodBShearAut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) {k t : ℕ}
    (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j)
    (c : F) : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  AlgEquiv.ofAlgHom (methodBShearEnd hchar b ht lam hconst c)
    (methodBShearEnd hchar b ht lam hconst (-c))
    (AlgHom.ext (methodBShearEnd_comp_neg hchar b ht lam hconst c))
    (AlgHom.ext fun x ↦ by
      simpa using methodBShearEnd_comp_neg hchar b ht lam hconst (-c) x)

/-- For any automorphism $\varphi$ constructed by **Method B** with parameters $(k, t, \lambda)$,
$E_\varphi$ is graded-isomorphic to $E_k = \mathrm{gradingEk}\;b\;k$ (`type1Aut` for
`type1DegK k`) (`arXiv:2508.15628`, Section 3.5, lines 778–780). -/
theorem methodBAut_gradedAlgEquiv_gradingEk (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    let φ := methodBAut hchar b ht lam hconst
    let _ := gradedAlgebraInducedZ2Grading hchar (methodBAut_involutive hchar b ht lam hconst)
    let _ := gradedAlgebraGradingEk hchar b k
    Nonempty (inducedZ2Grading φ ≃ₐᵍ[F] gradingEk hchar b k) := by
  intro φ instφ instEk
  let ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L := type1Aut hchar b (type1DegK k)
  let Φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
    methodBShearAut hchar b ht lam hconst (2 : F)⁻¹
  have hψ_prefix : ψ (methodBPrefix b k t) = -methodBPrefix b k t := by
    have hpref : ∀ r : ℕ, r ≤ k + t →
        ψ (orderedGenProd b r) =
          (if r ≤ k then (1 : F) else (-1 : F) ^ (r - k)) • orderedGenProd b r := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        let idx : ℕ+ := ⟨r + 1, Nat.succ_pos _⟩
        rw [orderedGenProd_succ, map_mul, ih (Nat.le_of_succ_le hr)]
        change (if r ≤ k then (1 : F) else (-1 : F) ^ (r - k)) • orderedGenProd b r *
            ψ (grassmannGen b idx) =
          (if r + 1 ≤ k then (1 : F) else (-1 : F) ^ (r + 1 - k)) •
            (orderedGenProd b r * grassmannGen b idx)
        rw [type1Aut_grassmannGen]
        by_cases hr1 : r + 1 ≤ k
        · have hr0 : r ≤ k := Nat.le_of_succ_le hr1
          have hdeg0 : type1DegK k idx = 0 := type1DegK_of_le hr1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdeg0 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h), one_smul, one_smul]
        · have hdeg1 : type1DegK k idx ≠ 0 := by
            rw [type1DegK_of_gt (not_le.mp hr1)]
            decide
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdeg1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hr1)]
          by_cases hr0 : r ≤ k
          · have hrk : r = k := by omega
            subst hrk
            simp [mul_neg]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), smul_mul_assoc, mul_neg,
              smul_neg, ← neg_smul]
            have hsub : r + 1 - k = (r - k) + 1 := by omega
            rw [hsub, pow_succ, mul_neg_one]
    rw [methodBPrefix_def, hpref (k + t) (le_refl _)]
    have ht_pos : 0 < t := by obtain ⟨r, rfl⟩ := ht; omega
    rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), Nat.add_sub_cancel_left, ht.neg_one_pow,
      neg_one_smul]
  have hconj : ∀ x : ExteriorAlgebra F L, ψ (Φ x) = Φ (φ x) := by
    have hcomp : ψ.toAlgHom.comp Φ.toAlgHom = Φ.toAlgHom.comp φ.toAlgHom := by
      refine ExteriorAlgebra.hom_ext_basis b fun n ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def]
      change ψ (methodBShearEnd hchar b ht lam hconst (2 : F)⁻¹ (grassmannGen b n)) =
        methodBShearEnd hchar b ht lam hconst (2 : F)⁻¹ (φ (grassmannGen b n))
      rw [methodBShearEnd_grassmannGen, methodBAut_grassmannGen]
      by_cases hn1 : (n : ℕ) ≤ k
      · have hn2 : (n : ℕ) ≤ k + t := by omega
        have hdeg0 : type1DegK k n = 0 := type1DegK_of_le hn1
        rw [methodBShearGenMap_of_le b k t lam _ hn2, methodBGenMap_of_le b k t lam hn1,
          methodBShearEnd_grassmannGen, methodBShearGenMap_of_le b k t lam _ hn2,
          type1Aut_grassmannGen, ite_eq_left_iff.mpr fun h ↦ absurd hdeg0 h]
      · by_cases hn2 : (n : ℕ) ≤ k + t
        · have hdeg1 : type1DegK k n ≠ 0 := by
            rw [type1DegK_of_gt (not_le.mp hn1)]
            decide
          rw [methodBShearGenMap_of_le b k t lam _ hn2,
            methodBGenMap_of_lt_le b k t lam (not_le.mp hn1) hn2, map_neg,
            methodBShearEnd_grassmannGen, methodBShearGenMap_of_le b k t lam _ hn2,
            type1Aut_grassmannGen, ite_eq_right_iff.mpr fun h ↦ absurd h hdeg1]
        · have hgt : k + t < (n : ℕ) := not_le.mp hn2
          have hgt_k : k < (n : ℕ) := by omega
          have hdeg1 : type1DegK k n ≠ 0 := by
            rw [type1DegK_of_gt hgt_k]
            decide
          rw [methodBShearGenMap_of_gt b k t lam _ hgt, methodBGenMap_of_gt b k t lam hgt,
            map_add, map_smul, map_mul, map_add, map_neg, map_smul,
            methodBShearEnd_grassmannGen, methodBShearGenMap_of_gt b k t lam _ hgt,
            methodBShearEnd_fixes_prefix_mul hchar b ht lam hconst _ hgt,
            hψ_prefix, type1Aut_grassmannGen, ite_eq_right_iff.mpr fun h ↦ absurd h hdeg1,
            neg_mul_neg]
          have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
          have hcoeff : -((2 : F)⁻¹ * lam n) + lam n = (2 : F)⁻¹ * lam n := by
            field_simp
            ring
          calc
            -grassmannGen b n + ((2 : F)⁻¹ * lam n) • (methodBPrefix b k t * grassmannGen b n)
                = -grassmannGen b n + (-((2 : F)⁻¹ * lam n) + lam n) •
                    (methodBPrefix b k t * grassmannGen b n) := by rw [hcoeff]
            _ = -(grassmannGen b n + ((2 : F)⁻¹ * lam n) •
                  (methodBPrefix b k t * grassmannGen b n)) +
                  lam n • (methodBPrefix b k t * grassmannGen b n) := by
                rw [add_smul, neg_smul, neg_add, ← add_assoc]
    exact AlgHom.congr_fun hcomp
  exact ⟨{ toAlgEquiv := Φ
           map_one' := map_one _
           map_zero' := map_zero _
           map_mem := fun {_ _} hx ↦
             Superalgebra.map_mem_involutionGrading_of_conj Φ hconj hx }⟩

/-- For any automorphism $\varphi$ constructed by **Method B**, there exists an involutive
automorphism $\psi$ of type 1 such that $E_\varphi$ and $E_\psi$ are graded-isomorphic
superalgebras (`arXiv:2508.15628`, Section 3.5, lines 778–780). -/
theorem methodBAut_gradedAlgEquiv_type1 (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {k t : ℕ} (ht : Odd t) (lam : ℕ+ → F)
    (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j) :
    HasGradedIsoToType1 hchar (methodBAut hchar b ht lam hconst)
      (methodBAut_involutive hchar b ht lam hconst) := by
  let φ := methodBAut hchar b ht lam hconst
  let ψ := type1Aut hchar b (type1DegK k)
  have hψ : ∀ x, ψ (ψ x) = x := type1Aut_involutive hchar b (type1DegK k)
  refine ⟨ψ, hψ, type1Aut_isType1 hchar b (type1DegK k), ?_⟩
  obtain ⟨e⟩ := methodBAut_gradedAlgEquiv_gradingEk hchar b ht lam hconst
  let _ := gradedAlgebraInducedZ2Grading hchar (methodBAut_involutive hchar b ht lam hconst)
  let _ := gradedAlgebraGradingEk hchar b k
  let _ := gradedAlgebraInducedZ2Grading hchar hψ
  exact ⟨{ toAlgEquiv := e.toAlgEquiv
           map_one' := e.map_one'
           map_zero' := e.map_zero'
           map_mem := fun {_ _} hx ↦ e.map_mem hx }⟩

end MethodBType1

/-! ### 3. Method C superalgebras are graded-isomorphic to type-1 superalgebras -/

section MethodCType1

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Generator map for the unipotent shear automorphism $\Phi_C(c)$ associated to Method C,
sending $e_i \mapsto e_i + c \epsilon_i w_i$. -/
@[expose] noncomputable def methodCShearGenMap (b : Module.Basis ℕ+ F L) (c : F) (i : ℕ+) :
    ExteriorAlgebra F L :=
  grassmannGen b i + (c * epsilonVal F i) • methodCWord b i

/-- Definitional unfolding of `methodCShearGenMap`. -/
theorem methodCShearGenMap_def (b : Module.Basis ℕ+ F L) (c : F) (i : ℕ+) :
    methodCShearGenMap b c i =
      grassmannGen b i + (c * epsilonVal F i) • methodCWord b i := rfl

private lemma methodCShearGenMap_mem_canonical_one (b : Module.Basis ℕ+ F L) (c : F) (i : ℕ+) :
    methodCShearGenMap b c i ∈ canonicalGrassmannGrading F L 1 := by
  rw [methodCShearGenMap_def]
  refine add_mem (grassmannGen_mem_canonical_one b i)
    (Submodule.smul_mem _ _ ?_)
  rw [methodCWord_def, orderedGenProd_eq_monomialBasis, canonicalGrassmannGrading_one_eq_span b]
  refine Submodule.subset_span ⟨orderedGenFinset (2 * (i : ℕ) + 1), ?_, rfl⟩
  rw [card_orderedGenFinset]
  exact ⟨(i : ℕ), rfl⟩

private lemma methodCShearGenMap_antiComm (b : Module.Basis ℕ+ F L) (c : F) (i j : ℕ+) :
    methodCShearGenMap b c i * methodCShearGenMap b c j +
      methodCShearGenMap b c j * methodCShearGenMap b c i = 0 :=
  odd_mul_odd_antiComm b
    (methodCShearGenMap_mem_canonical_one b c i)
    (methodCShearGenMap_mem_canonical_one b c j)

/-- The `F`-algebra endomorphism induced by `methodCShearGenMap`. -/
noncomputable def methodCShearEnd (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (c : F) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (methodCShearGenMap b c) (methodCShearGenMap_antiComm b c)

private lemma methodCShearEnd_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (c : F) (i : ℕ+) :
    methodCShearEnd hchar b c (grassmannGen b i) = methodCShearGenMap b c i :=
  endomorphismOfAntiComm_grassmannGen hchar b _ _ i

private lemma methodCShearEnd_fixes_methodCWord (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (c : F) (i : ℕ+) :
    methodCShearEnd hchar b c (methodCWord b i) = methodCWord b i := by
  let g := methodCShearEnd hchar b c
  have hprefix : ∀ r : ℕ, 2 ≤ r → g (orderedGenProd b r) = orderedGenProd b r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      have h2 : orderedGenProd b 2 = grassmannGen b 1 * grassmannGen b 2 := by
        rw [orderedGenProd_succ b 1, orderedGenProd_succ b 0, orderedGenProd_zero, one_mul]
        rfl
      rw [h2, map_mul, methodCShearEnd_grassmannGen, methodCShearEnd_grassmannGen,
        methodCShearGenMap_def, methodCShearGenMap_def]
      have h1w : grassmannGen b 1 * methodCWord b 2 = 0 :=
        grassmannGen_mul_orderedGenProd_eq_zero b (j := 1) (m := 2 * 2 + 1) (by decide)
      have hw2 : methodCWord b 1 * grassmannGen b 2 = 0 :=
        orderedGenProd_mul_grassmannGen_eq_zero b (j := 2) (m := 2 * 1 + 1) (by decide)
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        h1w, hw2, methodCWord_mul_eq_zero, smul_zero, smul_zero, smul_zero,
        add_zero, add_zero, add_zero]
    | succ r hr ih =>
      let idx : ℕ+ := ⟨r + 1, Nat.succ_pos _⟩
      rw [orderedGenProd_succ b r, map_mul, ih]
      change orderedGenProd b r * g (grassmannGen b idx) = orderedGenProd b r * grassmannGen b idx
      rw [methodCShearEnd_grassmannGen, methodCShearGenMap_def, mul_add, mul_smul_comm]
      have hw_tail : orderedGenProd b r * methodCWord b idx = 0 := by
        rw [methodCWord_def]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        let idx' : ℕ+ := ⟨r' + 1, Nat.succ_pos _⟩
        have hle : (idx' : ℕ) ≤ 2 * (idx : ℕ) + 1 := by
          change r' + 1 ≤ 2 * (r' + 1 + 1) + 1
          omega
        rw [orderedGenProd_succ b r', mul_assoc,
          grassmannGen_mul_orderedGenProd_eq_zero b (j := idx') hle, mul_zero]
      rw [hw_tail, smul_zero, add_zero]
  rw [methodCWord_def]
  exact hprefix (2 * (i : ℕ) + 1) (by have := i.pos; omega)

private lemma methodCShearEnd_comp_neg (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (c : F) (x : ExteriorAlgebra F L) :
    methodCShearEnd hchar b c (methodCShearEnd hchar b (-c) x) = x := by
  have hcomp :
      (methodCShearEnd hchar b c).comp (methodCShearEnd hchar b (-c)) =
        AlgHom.id F (ExteriorAlgebra F L) := by
    refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def, methodCShearEnd_grassmannGen,
      methodCShearGenMap_def, map_add, map_smul, methodCShearEnd_grassmannGen,
      methodCShearGenMap_def, methodCShearEnd_fixes_methodCWord hchar b c i,
      neg_mul, neg_smul, add_assoc, add_neg_cancel, add_zero]
  exact AlgHom.congr_fun hcomp x

/-- The unipotent shear automorphism $\Phi_C(c)$ of `ExteriorAlgebra F L` associated to Method C. -/
noncomputable def methodCShearAut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (c : F) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  AlgEquiv.ofAlgHom (methodCShearEnd hchar b c) (methodCShearEnd hchar b (-c))
    (AlgHom.ext (methodCShearEnd_comp_neg hchar b c))
    (AlgHom.ext fun x ↦ by simpa using methodCShearEnd_comp_neg hchar b (-c) x)

/-- For the automorphism $\varphi = \mathrm{methodCAut}\;\mathrm{hchar}\;b$ constructed by
**Method C**, there exists an involutive automorphism $\psi$ of type 1 such that $E_\varphi$ and
$E_\psi$ are graded-isomorphic superalgebras (`arXiv:2508.15628`, Section 3.5, lines 778–780). -/
theorem methodCAut_gradedAlgEquiv_type1 (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    HasGradedIsoToType1 hchar (methodCAut hchar b) (methodCAut_involutive hchar b) := by
  let φ := methodCAut hchar b
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  let degC : ℕ+ → ZMod 2 := fun i ↦ if epsilonSign i = 1 then 0 else 1
  let ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L := type1Aut hchar b degC
  let Φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
    methodCShearAut hchar b (-(2 : F)⁻¹)
  have hψ_gen : ∀ i : ℕ+, ψ (grassmannGen b i) = epsilonVal F i • grassmannGen b i := fun i ↦ by
    dsimp only [ψ]
    rw [type1Aut_grassmannGen]
    rcases epsilonSign_eq_one_or_neg_one i with h | h
    · have h0 : degC i = 0 := by simp [degC, h]
      have hv : epsilonVal F i = 1 := by simp [epsilonVal_def, h]
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h0 h', hv, one_smul]
    · have h1 : degC i ≠ 0 := by simp [degC, h]
      have hv : epsilonVal F i = -1 := by simp [epsilonVal_def, h]
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h1, hv, neg_one_smul]
  have hψ_word : ∀ i : ℕ+, ψ (methodCWord b i) = -epsilonVal F i • methodCWord b i := fun i ↦ by
    have hprefix : ∀ r : ℕ, 1 ≤ r →
        ψ (orderedGenProd b r) =
          ((List.finRange r).map fun k ↦ epsilonVal F ⟨k.1 + 1, Nat.succ_pos _⟩).prod •
            orderedGenProd b r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        rw [orderedGenProd_succ b 0, orderedGenProd_zero, one_mul, hψ_gen ⟨1, Nat.succ_pos _⟩]
        simp [List.finRange_succ]
      | succ r hr ih =>
        let idx : ℕ+ := ⟨r + 1, Nat.succ_pos _⟩
        rw [orderedGenProd_succ b r, map_mul, ih, hψ_gen idx, smul_mul_smul_comm,
          List.finRange_succ_last, List.map_append, List.prod_append, List.map_map,
          List.map_singleton, List.prod_singleton]
        rfl
    rw [methodCWord_def, hprefix (2 * (i : ℕ) + 1) (by have := i.pos; omega),
      list_prod_epsilonVal_eq_neg F i]
  have hconj : ∀ x : ExteriorAlgebra F L, ψ (Φ x) = Φ (φ x) := by
    have hcomp : ψ.toAlgHom.comp Φ.toAlgHom = Φ.toAlgHom.comp φ.toAlgHom := by
      refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def]
      change ψ (methodCShearEnd hchar b (-(2 : F)⁻¹) (grassmannGen b i)) =
        methodCShearEnd hchar b (-(2 : F)⁻¹) (φ (grassmannGen b i))
      rw [methodCShearEnd_grassmannGen, methodCShearGenMap_def, methodCAut_grassmannGen,
        methodCGenMap_def, map_add, map_smul, map_add, map_smul, methodCShearEnd_grassmannGen,
        methodCShearGenMap_def, methodCShearEnd_fixes_methodCWord hchar b (-(2 : F)⁻¹) i,
        hψ_gen i, hψ_word i, neg_mul, neg_smul, smul_smul, mul_neg, neg_smul, neg_neg,
        mul_assoc (2 : F)⁻¹, epsilonVal_mul_self F i, mul_one,
        smul_add, smul_smul, mul_neg, neg_smul, ← mul_assoc,
        mul_right_comm (epsilonVal F i) (2 : F)⁻¹ (epsilonVal F i),
        epsilonVal_mul_self F i, one_mul]
      have hcoeff : -(2 : F)⁻¹ + (1 : F) = (2 : F)⁻¹ := by
        field_simp
        ring
      calc
        epsilonVal F i • grassmannGen b i + (2 : F)⁻¹ • methodCWord b i
            = epsilonVal F i • grassmannGen b i + (-(2 : F)⁻¹ + (1 : F)) • methodCWord b i := by
              rw [hcoeff]
        _ = epsilonVal F i • grassmannGen b i +
              -((2 : F)⁻¹ • methodCWord b i) + methodCWord b i := by
              rw [add_smul, neg_smul, one_smul, add_assoc]
    exact AlgHom.congr_fun hcomp
  exact ⟨ψ, type1Aut_involutive hchar b degC, type1Aut_isType1 hchar b degC,
    ⟨gradedAlgEquivOfConj hchar
      (methodCAut_involutive hchar b) (type1Aut_involutive hchar b degC) Φ hconj⟩⟩

end MethodCType1

/-! ### 4. Unified Section 3.5 Theorem and Open Conjecture -/

section UnifiedTheoremAndConjecture

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Predicate expressing that an algebra automorphism $\varphi : E \simeqₐ[F] E$ is constructed
by Method A (`methodAAut`), Method B (`methodBAut`), or Method C (`methodCAut`) with respect to
a countable basis `b : Module.Basis ℕ+ F L` (`arXiv:2508.15628`, Section 3.5, line 778). -/
@[expose] def IsConstructedByMethodABC (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) : Prop :=
  (∃ (I Ipos Ineg : Set ℕ+) (hunion : Ipos ∪ Ineg = I) (hdisj : Disjoint Ipos Ineg)
      (d : ℕ+ → ExteriorAlgebra F L)
      (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
      (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg),
      φ = methodAAut hchar b hunion hdisj d hd_odd hd_adm) ∨
  (∃ (k t : ℕ) (ht : Odd t) (lam : ℕ+ → F)
      (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j),
      φ = methodBAut hchar b ht lam hconst) ∨
  (φ = methodCAut hchar b)

/-- Definitional unfolding of `IsConstructedByMethodABC`. -/
theorem isConstructedByMethodABC_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L) :
    IsConstructedByMethodABC hchar b φ =
      ((∃ (I Ipos Ineg : Set ℕ+) (hunion : Ipos ∪ Ineg = I) (hdisj : Disjoint Ipos Ineg)
          (d : ℕ+ → ExteriorAlgebra F L)
          (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
          (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg),
          φ = methodAAut hchar b hunion hdisj d hd_odd hd_adm) ∨
      (∃ (k t : ℕ) (ht : Odd t) (lam : ℕ+ → F)
          (hconst : Odd k ∨ ∀ i j : ℕ+, k + t < (i : ℕ) → k + t < (j : ℕ) → lam i = lam j),
          φ = methodBAut hchar b ht lam hconst) ∨
      (φ = methodCAut hchar b)) := rfl

/-- **Theorem** (`arXiv:2508.15628`, Section 3.5, lines 778–780): if $\varphi$ is an automorphism
constructed by Method A, Method B, or Method C, then there exists an involutive automorphism
$\psi$ of type 1 such that the induced superalgebras $E_\varphi$ and $E_\psi$ are
$\mathbb{Z}_2$-graded isomorphic. -/
theorem theorem_methodABC_gradedAlgEquiv_type1 (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hφ : ∀ x, φ (φ x) = x) (habc : IsConstructedByMethodABC hchar b φ) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφ
    ∃ ψ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L,
      ∃ hψ : ∀ x, ψ (ψ x) = x,
        let _ := gradedAlgebraInducedZ2Grading hchar hψ
        IsType1 ψ ∧ Nonempty (inducedZ2Grading φ ≃ₐᵍ[F] inducedZ2Grading ψ) := by
  intro instφ
  rcases habc with
    ⟨I, Ipos, Ineg, hunion, hdisj, d, hd_odd, hd_adm, rfl⟩ |
    ⟨k, t, ht, lam, hconst, rfl⟩ |
    rfl
  · exact methodAAut_gradedAlgEquiv_type1 hchar b hunion hdisj d hd_odd hd_adm
  · exact methodBAut_gradedAlgEquiv_type1 hchar b ht lam hconst
  · exact methodCAut_gradedAlgEquiv_type1 hchar b

/-- **Conjecture** (`arXiv:2508.15628`, Section 3.5, lines 791–793): over a field `F` with
`ringChar F ≠ 2`, `Superalgebra.GrassmannHomogeneousGradingConjectureAt F` holds if and only if
every $\mathbb{Z}_2$-grading (`GradedAlgebra`) on `ExteriorAlgebra F L` (for any countable-basis
space `b : Module.Basis ℕ+ F L`) is $\mathbb{Z}_2$-graded isomorphic to a homogeneous Grassmann
grading `ℬ` (`Superalgebra.IsHomogeneousGrassmannGrading ℬ`). -/
theorem grassmannGradingConjecture_iff_basis (b : Module.Basis ℕ+ F L) :
    Superalgebra.GrassmannHomogeneousGradingConjectureAt F ↔
      ∀ (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) [GradedAlgebra 𝒜],
        ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L)) (_ : GradedAlgebra ℬ),
          Superalgebra.IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (𝒜 ≃ₐᵍ[F] ℬ) :=
  Superalgebra.grassmannHomogeneousGradingConjectureAt_iff_basis b

/-- Unconditional verification of the Section 3.5 conjecture's conclusion for every superalgebra
$E_\varphi$ induced by an automorphism $\varphi$ constructed via Method A, Method B, or Method C:
$E_\varphi$ is graded-isomorphic to a homogeneous Grassmann grading `ℬ`
(`Superalgebra.IsHomogeneousGrassmannGrading ℬ`) under standard Lean axioms. -/
theorem theorem_methodABC_satisfies_conjecture (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {φ : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L}
    (hφ : ∀ x, φ (φ x) = x) (habc : IsConstructedByMethodABC hchar b φ) :
    let _ := gradedAlgebraInducedZ2Grading hchar hφ
    ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L)) (_ : GradedAlgebra ℬ),
      Superalgebra.IsHomogeneousGrassmannGrading ℬ ∧ Nonempty (inducedZ2Grading φ ≃ₐᵍ[F] ℬ) := by
  intro instφ
  obtain ⟨ψ, hψ, htype1, ⟨e⟩⟩ := theorem_methodABC_gradedAlgEquiv_type1 hchar b hφ habc
  let _ := gradedAlgebraInducedZ2Grading hchar hψ
  refine ⟨inducedZ2Grading ψ, inferInstance, ?_, ⟨e⟩⟩
  obtain ⟨γ, _, huniv⟩ := htype1
  refine Superalgebra.IsHomogeneousGrassmannGrading.of_basis γ fun i ↦ ?_
  have hi : i ∈ eigenvectorIndexSet ψ γ := huniv ▸ Set.mem_univ i
  rw [mem_eigenvectorIndexSet_iff] at hi
  rcases hi with hpos | hneg
  · exact ⟨0, mem_inducedZ2Grading_zero_iff.mpr hpos⟩
  · exact ⟨1, mem_inducedZ2Grading_one_iff.mpr hneg⟩

end UnifiedTheoremAndConjecture

end Papers.arxiv_2508_15628
