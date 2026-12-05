module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geertrui Van de Voorde, Ferdinando Zullo, "On the weight distribution of linear sets with
complementary weights and related constructions", arXiv:2511.20057 (v1),
https://arxiv.org/abs/2511.20057v1. Original paper copyright (c) 2025 Geertrui Van de Voorde,
Ferdinando Zullo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.FieldTheory.Finite.NormalBasis
public import Papers.arxiv_2511_20057.WeightCriteria

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Iterative Construction of Complementary-Weight Linear Sets with Many Weights

Formalization of Sections 5.1 (*"The weight distribution of
$L_{\mathbb{F}_{q^t}\times S_{f,\xi}}$"*) and 5.2 (*"A linear set with many different weights in
$\mathrm{PG}(1, q^{2^m})$ and its associated set of even type"*) of `arxiv:2511.20057` (*"On the
weight distribution of linear sets with complementary weights and related constructions"* by
Geertrui Van de Voorde and Ferdinando Zullo, `arXiv:2511.20057v1`) under standard Lean axioms:

1. **Product lift `Papers.arxiv_2511_20057.iteratedLiftSubmodule`**: given a quadratic extension
   $E / K / F$, $\xi \in E \setminus K$, and $f : K \to_F K$, the $F$-subspace
   $K \times S_{f, \xi} \le E \times E$.
2. **Weight-enumerator transfer (`Papers.arxiv_2511_20057.thm_bigfromsmall`)**:
   $L_{K \times S_{f,\xi}}$ has rank $[E : F] = 2t$, assigns weight $t$ to
   $\langle(1, 0)\rangle_E$ and $\langle(0, 1)\rangle_E$, matches
   $w_{L_f}(\langle(m_0, m_1)\rangle_K)$ at $\langle(1, m_0 + m_1 \xi)\rangle_E$, and has weight
   enumerator $2 X^t + (|K| - 1) W_{L_f}(X)$ (proved unconditionally for every $f : K \to_F K$,
   without needing $\langle(1, 0)\rangle_K \notin L_f$).
3. **Rank-$4$ subline lift (`Papers.arxiv_2511_20057.linearSetWeightEnum_rankFourLift`,
   `Papers.arxiv_2511_20057.frobeniusLinearMap_quadratic_weightEnum`,
   `Papers.arxiv_2511_20057.exists_rankFourLift_frobenius`)**: rank-$4$ linear sets in
   $\mathrm{PG}(1, q^4)$ of size $q^3 + q^2 - q + 1$ with two weight-$2$ points and
   $(q^2 - 1)(q + 1)$ weight-$1$ points, instantiated via Frobenius $x \mapsto x^q$.
4. **Iterated construction (`Papers.arxiv_2511_20057.exists_iteratedLinearSet`,
   `Papers.arxiv_2511_20057.exists_iteratedLinearSet_graph`)**: coherent tower construction over
   any finite field $F$, starting from any rank-$2$ linear set $L_{U_0}$ in $\mathrm{PG}(1, q^2)$,
   both as a subspace $U$ and in linearized-map graph form `LinearMap.graph g`.
5. **Linear sets with many weights over $\mathbb{F}_2$
   (`Papers.arxiv_2511_20057.exists_manyWeights_zmod_two`)**: explicit rank-$2^m$ linear sets
   $L_g$ in $\mathrm{PG}(1, 2^{2^m})$ realizing weights $1, 2, 2^2, \dots, 2^{m-1}$ with exact
   point counts.

## Main declarations

* `Papers.arxiv_2511_20057.iteratedLiftSubmodule`
* `Papers.arxiv_2511_20057.finrank_iteratedLiftSubmodule`
* `Papers.arxiv_2511_20057.linearSetWeight_iteratedLiftSubmodule_ptZero_ptInfty`
* `Papers.arxiv_2511_20057.linearSetWeight_iteratedLiftSubmodule_ptSlash`
* `Papers.arxiv_2511_20057.linearSetWeightEnum_iteratedLiftSubmodule`
* `Papers.arxiv_2511_20057.thm_bigfromsmall`
* `Papers.arxiv_2511_20057.linearSetWeightEnum_rankFourLift`
* `Papers.arxiv_2511_20057.frobeniusLinearMap_quadratic_weightEnum`
* `Papers.arxiv_2511_20057.exists_rankFourLift_frobenius`
* `Papers.arxiv_2511_20057.rankFourLift_zmod_two_witness`
* `Papers.arxiv_2511_20057.exists_iteratedLinearSet`
* `Papers.arxiv_2511_20057.exists_iteratedLinearSet_graph`
* `Papers.arxiv_2511_20057.exists_manyWeights_zmod_two`

## Source correspondence

* `main.tex` (Sections 5.1 and 5.2):
  * `\label{thm:bigfromsmall}` (lines 582–590): `Papers.arxiv_2511_20057.iteratedLiftSubmodule`,
    `Papers.arxiv_2511_20057.finrank_iteratedLiftSubmodule`,
    `Papers.arxiv_2511_20057.linearSetWeight_iteratedLiftSubmodule_ptZero`,
    `Papers.arxiv_2511_20057.linearSetWeight_iteratedLiftSubmodule_ptInfty`,
    `Papers.arxiv_2511_20057.linearSetWeight_iteratedLiftSubmodule_ptZero_ptInfty`,
    `Papers.arxiv_2511_20057.linearSetWeight_iteratedLiftSubmodule_ptSlash`,
    `Papers.arxiv_2511_20057.linearSetWeightEnum_iteratedLiftSubmodule`,
    `Papers.arxiv_2511_20057.thm_bigfromsmall`. Note that the source hypothesis
    $\langle(1, 0)\rangle_{\mathbb{F}_{q^t}} \notin L_f$ is unnecessary and omitted here, making
    the formalized theorem strictly stronger.
  * Example (lines 640–642): `Papers.arxiv_2511_20057.linearSetWeightEnum_rankFourLift`,
    `Papers.arxiv_2511_20057.frobeniusLinearMap_quadratic_weightEnum`,
    `Papers.arxiv_2511_20057.exists_rankFourLift_frobenius`,
    `Papers.arxiv_2511_20057.rankFourLift_zmod_two_witness`.
  * `\label{cor:iterating}` (lines 649–659): `Papers.arxiv_2511_20057.exists_iteratedLinearSet`,
    `Papers.arxiv_2511_20057.exists_iteratedLinearSet_graph`.
  * `\label{cor:manyweights}` (lines 668–680):
    `Papers.arxiv_2511_20057.exists_manyWeights_zmod_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20057

open scoped LinearAlgebra.Projectivization
open Polynomial Projectivization

universe u v

/-! ### 1. Lifted Product Submodule and Weight-Enumerator Transfer -/

section BigFromSmall

variable (K : Type*) {F E : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- The lifted $F$-subspace $K \times S_{f, \xi} \le E \times E$ associated with an
$F$-linear map $f : K \to_F K$ and $\xi \in E \setminus K$. -/
def iteratedLiftSubmodule (f : K →ₗ[F] K) (ξ : E) : Submodule F (E × E) :=
  (LinearMap.range (IsScalarTower.toAlgHom F K E).toLinearMap).prod (offsetGraphSubmodule f ξ)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.iteratedLiftSubmodule`. -/
theorem iteratedLiftSubmodule_def (f : K →ₗ[F] K) (ξ : E) :
    iteratedLiftSubmodule K f ξ =
      (LinearMap.range (IsScalarTower.toAlgHom F K E).toLinearMap).prod
        (offsetGraphSubmodule f ξ) := by
  rfl

variable {K}

/-- Membership characterization for `Papers.arxiv_2511_20057.iteratedLiftSubmodule`. -/
@[simp, grind =]
theorem mem_iteratedLiftSubmodule_iff {f : K →ₗ[F] K} {ξ : E} {p : E × E} :
    p ∈ iteratedLiftSubmodule K f ξ ↔
      (∃ a : K, algebraMap K E a = p.1) ∧
        (∃ u : K, algebraMap K E u + ξ * algebraMap K E (f u) = p.2) := by
  rw [iteratedLiftSubmodule_def, Submodule.mem_prod, LinearMap.mem_range,
    mem_offsetGraphSubmodule_iff]
  rfl

private lemma finrank_range_toAlgHom :
    Module.finrank F (LinearMap.range (IsScalarTower.toAlgHom F K E).toLinearMap) =
      Module.finrank F K :=
  LinearMap.finrank_range_of_inj (algebraMap K E).injective

/-- Rank of the lifted linear set $L_{K \times S_{f, \xi}}$: in a quadratic extension $E / K$ with
$\xi \in E \setminus K$, $\dim_F(K \times S_{f, \xi}) = [E : F]$. -/
theorem finrank_iteratedLiftSubmodule [Module.Finite F K] (hKE : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K) :
    Module.finrank F (iteratedLiftSubmodule K f ξ) = Module.finrank F E := by
  have _ : Module.Finite F (LinearMap.range (IsScalarTower.toAlgHom F K E).toLinearMap) :=
    Module.Finite.range _
  have _ : Module.Finite F (offsetGraphSubmodule f ξ) := by
    rw [offsetGraphSubmodule_def]
    exact Module.Finite.range (offsetGraphMap f ξ)
  rw [iteratedLiftSubmodule_def,
    (prodSubmoduleEquiv (LinearMap.range (IsScalarTower.toAlgHom F K E).toLinearMap)
      (offsetGraphSubmodule f ξ)).finrank_eq,
    Module.finrank_prod, finrank_range_toAlgHom, finrank_offsetGraphSubmodule hξ,
    ← Module.finrank_mul_finrank F K E, hKE]
  omega

/-- Weight of $\langle(1, 0)\rangle_E$ in $L_{K \times S_{f, \xi}}$ equals $[K : F]$. -/
theorem linearSetWeight_iteratedLiftSubmodule_ptZero (f : K →ₗ[F] K) (ξ : E) :
    linearSetWeight E (iteratedLiftSubmodule K f ξ) (ptZero E) = Module.finrank F K := by
  rw [iteratedLiftSubmodule_def, linearSetWeight_prod_ptZero, finrank_range_toAlgHom]

/-- Weight of $\langle(0, 1)\rangle_E$ in $L_{K \times S_{f, \xi}}$ equals $[K : F]$. -/
theorem linearSetWeight_iteratedLiftSubmodule_ptInfty
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K) :
    linearSetWeight E (iteratedLiftSubmodule K f ξ) (ptInfty E) = Module.finrank F K := by
  rw [iteratedLiftSubmodule_def, linearSetWeight_prod_ptInfty, finrank_offsetGraphSubmodule hξ]

/-- Weights of $\langle(1, 0)\rangle_E$ and $\langle(0, 1)\rangle_E$ in $L_{K \times S_{f, \xi}}$
both equal $[K : F]$. -/
theorem linearSetWeight_iteratedLiftSubmodule_ptZero_ptInfty
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K) :
    linearSetWeight E (iteratedLiftSubmodule K f ξ) (ptZero E) = Module.finrank F K ∧
      linearSetWeight E (iteratedLiftSubmodule K f ξ) (ptInfty E) = Module.finrank F K :=
  ⟨linearSetWeight_iteratedLiftSubmodule_ptZero f ξ,
    linearSetWeight_iteratedLiftSubmodule_ptInfty hξ f⟩

/-- Weight transfer at points $\langle(1, m_0 + m_1 \xi)\rangle_E$: for every
$(m_0, m_1) \in K \times K \setminus \{(0, 0)\}$, the weight of
$\langle(1, m_0 + m_1 \xi)\rangle_E$ in $L_{K \times S_{f, \xi}}$ equals the weight of
$\langle(m_0, m_1)\rangle_K$ in $L_f$. -/
theorem linearSetWeight_iteratedLiftSubmodule_ptSlash (hKE : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K)
    {m₀ m₁ : K} (hm : (m₀, m₁) ≠ (0, 0)) :
    linearSetWeight E (iteratedLiftSubmodule K f ξ)
        (ptSlash (algebraMap K E m₀ + algebraMap K E m₁ * ξ)) =
      linearSetWeight K (LinearMap.graph f) (mk K (m₀, m₁) hm) := by
  classical
  let m : E := algebraMap K E m₀ + algebraMap K E m₁ * ξ
  let U : Submodule F (E × E) := iteratedLiftSubmodule K f ξ
  let b : Module.Basis (Fin 2) K E := TauCeti.quadraticExtensionBasis K E hξ hKE
  have hb_repr_add : ∀ u v : K,
      b.repr (algebraMap K E u + ξ * algebraMap K E v) 0 = u ∧
        b.repr (algebraMap K E u + ξ * algebraMap K E v) 1 = v := by
    intro u v
    have heq : algebraMap K E u + ξ * algebraMap K E v = u • b 0 + v • b 1 := by
      rw [TauCeti.quadraticExtensionBasis_zero, TauCeti.quadraticExtensionBasis_one,
        Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm _ ξ]
    rw [heq, map_add, map_smul, map_smul]
    simp
  have hrepr_smulF : ∀ (c : F) (y : E) (i : Fin 2), b.repr (c • y) i = c • b.repr y i := by
    intro c y i
    rw [← algebraMap_smul K c y, map_smul, Finsupp.smul_apply, algebraMap_smul]
  have h_eq_E : ∀ (p : E × E),
      p ∈ ((E ∙ ((1 : E), m)).restrictScalars F) ⊓ U →
        ∃ a : K, p.1 = algebraMap K E a ∧
          b.repr p.2 0 = a * m₀ ∧ b.repr p.2 1 = a * m₁ ∧
          b.repr p.2 1 = f (b.repr p.2 0) := by
    rintro ⟨x, y⟩ ⟨hp1, hp2⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp1
    have hcx : c = x := by simpa using congrArg Prod.fst hc
    have hcy : x * m = y := by simpa [hcx, mul_comm] using congrArg Prod.snd hc
    obtain ⟨⟨a, ha⟩, ⟨u, hu⟩⟩ := mem_iteratedLiftSubmodule_iff.mp hp2
    change algebraMap K E a = x at ha
    change algebraMap K E u + ξ * algebraMap K E (f u) = y at hu
    have hy_prod : y = algebraMap K E (a * m₀) + ξ * algebraMap K E (a * m₁) := by
      rw [← hcy, ← ha, show m = algebraMap K E m₀ + algebraMap K E m₁ * ξ from rfl]
      simp only [map_mul]
      ring
    have h01 := hb_repr_add (a * m₀) (a * m₁)
    have hu01 := hb_repr_add u (f u)
    rw [← hy_prod] at h01
    rw [hu] at hu01
    refine ⟨a, ha.symm, h01.1, h01.2, ?_⟩
    rw [hu01.2, hu01.1]
  let α : K × K → K := fun q ↦ if m₀ ≠ 0 then q.1 / m₀ else q.2 / m₁
  have hm_or : m₀ ≠ 0 ∨ m₁ ≠ 0 := by
    by_contra! h
    exact hm (Prod.ext h.1 h.2)
  have hα_mul : ∀ (q : K × K) (c : K), c • (m₀, m₁) = q →
      α q * m₀ = q.1 ∧ α q * m₁ = q.2 := by
    intro q c hc
    have hc1 : c * m₀ = q.1 := congrArg Prod.fst hc
    have hc2 : c * m₁ = q.2 := congrArg Prod.snd hc
    have hαc : α q = c := by
      dsimp only [α]
      split_ifs with hm0
      · rw [← hc1, mul_div_cancel_right₀ _ hm0]
      · have hm1 : m₁ ≠ 0 := hm_or.resolve_left hm0
        rw [← hc2, mul_div_cancel_right₀ _ hm1]
    rw [hαc]
    exact ⟨hc1, hc2⟩
  let e : ↥(((E ∙ ((1 : E), m)).restrictScalars F) ⊓ U) ≃ₗ[F]
      ↥(((K ∙ (m₀, m₁)).restrictScalars F) ⊓ LinearMap.graph f) :=
    { toFun := fun p ↦ ⟨(b.repr p.1.2 0, b.repr p.1.2 1), by
        obtain ⟨a, _, hr0, hr1, hgr⟩ := h_eq_E p.1 p.2
        refine ⟨?_, (LinearMap.mem_graph_iff f _).mpr hgr⟩
        change (b.repr p.1.2 0, b.repr p.1.2 1) ∈ K ∙ (m₀, m₁)
        rw [Submodule.mem_span_singleton]
        exact ⟨a, Prod.ext (by simp [hr0]) (by simp [hr1])⟩⟩
      invFun := fun q ↦
        ⟨(algebraMap K E (α q.1), algebraMap K E q.1.1 + ξ * algebraMap K E q.1.2), by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp q.2.1
          obtain ⟨hq1, hq2⟩ := hα_mul q.1 c hc
          have hgr : q.1.2 = f q.1.1 := (LinearMap.mem_graph_iff f q.1).mp q.2.2
          refine ⟨?_, mem_iteratedLiftSubmodule_iff.mpr ⟨⟨α q.1, rfl⟩, ⟨q.1.1, by rw [hgr]⟩⟩⟩
          change (algebraMap K E (α q.1), algebraMap K E q.1.1 + ξ * algebraMap K E q.1.2) ∈
            E ∙ ((1 : E), m)
          rw [Submodule.mem_span_singleton]
          refine ⟨algebraMap K E (α q.1), Prod.ext ?_ ?_⟩
          · rw [Prod.smul_mk, smul_eq_mul, mul_one]
          · change algebraMap K E (α q.1) * (algebraMap K E m₀ + algebraMap K E m₁ * ξ) = _
            rw [mul_add, ← map_mul, hq1, ← mul_assoc, ← map_mul, hq2, mul_comm _ ξ]⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext (Prod.ext (by simp [map_add]) (by simp [map_add]))
      map_smul' := fun c p ↦ Subtype.ext (Prod.ext (hrepr_smulF c p.1.2 0) (hrepr_smulF c p.1.2 1))
      left_inv := fun ⟨⟨x, y⟩, hp⟩ ↦ by
        obtain ⟨a, hxa, hr0, hr1, _⟩ := h_eq_E (x, y) hp
        have hαa : α (b.repr y 0, b.repr y 1) = a := by
          dsimp only [α]
          split_ifs with hm0
          · rw [hr0, mul_div_cancel_right₀ _ hm0]
          · have hm1 : m₁ ≠ 0 := hm_or.resolve_left hm0
            rw [hr1, mul_div_cancel_right₀ _ hm1]
        have hy_sum := (b.sum_repr y).symm
        rw [Fin.sum_univ_two, TauCeti.quadraticExtensionBasis_zero,
          TauCeti.quadraticExtensionBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one,
          mul_comm _ ξ] at hy_sum
        refine Subtype.ext (Prod.ext ?_ ?_)
        · change algebraMap K E (α (b.repr y 0, b.repr y 1)) = x
          rw [hαa]
          exact hxa.symm
        · change algebraMap K E (b.repr y 0) + ξ * algebraMap K E (b.repr y 1) = y
          exact hy_sum.symm
      right_inv := fun ⟨⟨u, v⟩, _⟩ ↦ by
        have h01 := hb_repr_add u v
        exact Subtype.ext (Prod.ext h01.1 h01.2) }
  rw [linearSetWeight_def, linearSetWeight_def, ptSlash_def, submodule_mk, submodule_mk]
  exact e.finrank_eq

/-- Weight enumerator identity for $L_{K \times S_{f, \xi}}$:
$$W_{L_{K \times S_{f, \xi}}}(X) = 2 X^{[K : F]} + (|K| - 1)\,W_{L_f}(X).$$ -/
theorem linearSetWeightEnum_iteratedLiftSubmodule [Finite K] [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    (f : K →ₗ[F] K) :
    linearSetWeightEnum E (iteratedLiftSubmodule K f ξ) =
      2 * Polynomial.X ^ Module.finrank F K +
        Polynomial.C (Nat.card K - 1) * linearSetWeightEnum K (LinearMap.graph f) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F K := Module.Finite.of_finite
  have _ : Module.Finite F (iteratedLiftSubmodule K f ξ) := Module.Finite.of_finite
  have _ : Module.Finite F (LinearMap.graph f) := Module.Finite.of_finite
  let U : Submodule F (E × E) := iteratedLiftSubmodule K f ξ
  let t : ℕ := Module.finrank F K
  have ht_pos : 0 < t := Module.finrank_pos
  have hw0 : linearSetWeight E U (ptZero E) = t :=
    linearSetWeight_iteratedLiftSubmodule_ptZero f ξ
  have hwinf : linearSetWeight E U (ptInfty E) = t :=
    linearSetWeight_iteratedLiftSubmodule_ptInfty hξ f
  have hmem0 : ptZero E ∈ linearSet E U :=
    (linearSetWeight_pos_iff_mem_linearSet U (ptZero E)).mp (hw0 ▸ ht_pos)
  have hmeminf : ptInfty E ∈ linearSet E U :=
    (linearSetWeight_pos_iff_mem_linearSet U (ptInfty E)).mp (hwinf ▸ ht_pos)
  let b : Module.Basis (Fin 2) K E := TauCeti.quadraticExtensionBasis K E hξ hKE
  ext w
  rw [coeff_linearSetWeightEnum, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul,
    coeff_linearSetWeightEnum]
  by_cases hw_zero : w = 0
  · subst hw_zero
    have hct : (0 : ℕ) ≠ t := ht_pos.ne'.symm
    simp [t, hct]
  · simp only [hw_zero, ↓reduceIte]
    have hcoeff_two : 2 * (if w = t then (1 : ℕ) else 0) = if w = t then 2 else 0 := by
      split_ifs <;> rfl
    change _ = 2 * (if w = t then (1 : ℕ) else 0) + _
    rw [hcoeff_two]
    let Sw : Set (ℙ E (E × E)) := {P ∈ linearSet E U | linearSetWeight E U P = w}
    let Sw0 : Set (ℙ E (E × E)) :=
      {P ∈ linearSet E U | P ≠ ptZero E ∧ P ≠ ptInfty E ∧ linearSetWeight E U P = w}
    let Sbd : Set (ℙ E (E × E)) :=
      if w = t then {ptZero E, ptInfty E} else ∅
    have hSw_eq : Sw = Sbd ∪ Sw0 := by
      ext P
      simp only [Sw, Sbd, Sw0, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hPU, hPw⟩
        by_cases h0 : P = ptZero E
        · subst h0
          have hwt : w = t := hPw.symm.trans hw0
          left; simp [hwt]
        · by_cases hinf : P = ptInfty E
          · subst hinf
            have hwt : w = t := hPw.symm.trans hwinf
            left; simp [hwt]
          · exact Or.inr ⟨hPU, h0, hinf, hPw⟩
      · rintro (h | ⟨hPU, _, _, hPw⟩)
        · split_ifs at h with hwt
          · rcases h with rfl | rfl
            · exact ⟨hmem0, hwt ▸ hw0⟩
            · exact ⟨hmeminf, hwt ▸ hwinf⟩
          · exact False.elim h
        · exact ⟨hPU, hPw⟩
    have hdisj : Disjoint Sbd Sw0 := by
      rw [Set.disjoint_left]
      intro P hP1 hP2
      dsimp only [Sbd] at hP1
      split_ifs at hP1 with hwt
      · rcases hP1 with rfl | rfl
        · exact hP2.2.1 rfl
        · exact hP2.2.2.1 rfl
      · exact hP1
    let Qw : Set (ℙ K (K × K)) :=
      {Q ∈ linearSet K (LinearMap.graph f) | linearSetWeight K (LinearMap.graph f) Q = w}
    let φ : Kˣ × Qw → ℙ E (E × E) := fun ⟨u, Q⟩ ↦
      ptSlash (algebraMap K E (u : K) *
        (algebraMap K E Q.1.rep.1 + algebraMap K E Q.1.rep.2 * ξ))
    have hφ_mem : ∀ p : Kˣ × Qw, φ p ∈ Sw0 := by
      rintro ⟨u, Q, hQG, hQw⟩
      have hm_ne : ((u : K) * Q.rep.1, (u : K) * Q.rep.2) ≠ (0, 0) := by
        intro h
        have hq : (u : K) • Q.rep = 0 := Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
        exact Q.rep_ne_zero ((smul_eq_zero.mp hq).resolve_left u.ne_zero)
      have hm_eq : algebraMap K E (u : K) *
            (algebraMap K E Q.rep.1 + algebraMap K E Q.rep.2 * ξ) =
          algebraMap K E ((u : K) * Q.rep.1) +
            algebraMap K E ((u : K) * Q.rep.2) * ξ := by
        simp only [map_mul]; ring
      have hm_nz : algebraMap K E (u : K) *
          (algebraMap K E Q.rep.1 + algebraMap K E Q.rep.2 * ξ) ≠ 0 := by
        rw [hm_eq]
        intro h0
        have hcomb : ((u : K) * Q.rep.1) • (1 : E) + ((u : K) * Q.rep.2) • ξ = 0 := by
          simpa [Algebra.smul_def] using h0
        have hli : LinearIndependent K ![(1 : E), ξ] :=
          (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap K E).mpr hξ
        have hc := Fintype.linearIndependent_iff.mp hli
          ![(u : K) * Q.rep.1, (u : K) * Q.rep.2]
          (by simpa [Fin.sum_univ_two] using hcomb)
        exact hm_ne (Prod.ext (hc 0) (hc 1))
      have hwt_eq : linearSetWeight E U (φ ⟨u, Q, hQG, hQw⟩) = w := by
        dsimp only [φ]
        rw [hm_eq, linearSetWeight_iteratedLiftSubmodule_ptSlash hKE hξ f hm_ne]
        have hmk : mk K ((u : K) * Q.rep.1, (u : K) * Q.rep.2) hm_ne = Q := by
          calc mk K ((u : K) * Q.rep.1, (u : K) * Q.rep.2) hm_ne
              = mk K ((u : K) • Q.rep) hm_ne := rfl
            _ = mk K Q.rep Q.rep_ne_zero :=
                (mk_eq_mk_iff' K _ _ hm_ne Q.rep_ne_zero).mpr ⟨(u : K), rfl⟩
            _ = Q := Q.mk_rep
        rw [hmk, hQw]
      have hmemU : φ ⟨u, Q, hQG, hQw⟩ ∈ linearSet E U :=
        (linearSetWeight_pos_iff_mem_linearSet U _).mp (by omega)
      have hne0 : φ ⟨u, Q, hQG, hQw⟩ ≠ ptZero E := by
        dsimp only [φ]
        rw [← ptSlash_zero_eq_ptZero, ne_eq, ptSlash_inj]
        exact hm_nz
      exact ⟨hmemU, hne0, ptSlash_ne_ptInfty _, hwt_eq⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨u₁, Q₁, hQG₁, hQw₁⟩ ⟨u₂, Q₂, hQG₂, hQw₂⟩ heq
      dsimp only [φ] at heq
      rw [ptSlash_inj] at heq
      have heq' :
          algebraMap K E ((u₁ : K) * Q₁.rep.1) + algebraMap K E ((u₁ : K) * Q₁.rep.2) * ξ =
            algebraMap K E ((u₂ : K) * Q₂.rep.1) +
              algebraMap K E ((u₂ : K) * Q₂.rep.2) * ξ := by
        simpa only [map_mul, mul_add, mul_assoc] using heq
      have hdiff :
          ((u₁ : K) * Q₁.rep.1 - (u₂ : K) * Q₂.rep.1) • (1 : E) +
            ((u₁ : K) * Q₁.rep.2 - (u₂ : K) * Q₂.rep.2) • ξ = 0 := by
        simp only [Algebra.smul_def, map_sub, mul_one, sub_mul]
        linear_combination heq'
      have hli : LinearIndependent K ![(1 : E), ξ] :=
        (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap K E).mpr hξ
      have hc := Fintype.linearIndependent_iff.mp hli
        ![(u₁ : K) * Q₁.rep.1 - (u₂ : K) * Q₂.rep.1,
          (u₁ : K) * Q₁.rep.2 - (u₂ : K) * Q₂.rep.2]
        (by simpa [Fin.sum_univ_two] using hdiff)
      have hfst : (u₁ : K) * Q₁.rep.1 = (u₂ : K) * Q₂.rep.1 := sub_eq_zero.mp (hc 0)
      have hsnd : (u₁ : K) * Q₁.rep.2 = (u₂ : K) * Q₂.rep.2 := sub_eq_zero.mp (hc 1)
      have hsmul : (u₁ : K) • Q₁.rep = (u₂ : K) • Q₂.rep := Prod.ext hfst hsnd
      have hQ_eq : Q₁ = Q₂ := by
        rw [← Q₁.mk_rep, ← Q₂.mk_rep]
        exact (mk_eq_mk_iff' K _ _ Q₁.rep_ne_zero Q₂.rep_ne_zero).mpr
          ⟨(u₁ : K)⁻¹ * (u₂ : K), by
            rw [mul_smul, ← hsmul, smul_smul, inv_mul_cancel₀ u₁.ne_zero, one_smul]⟩
      subst hQ_eq
      have hu_eq : u₁ = u₂ := by
        ext
        by_cases h1 : Q₁.rep.1 = 0
        · have h2 : Q₁.rep.2 ≠ 0 := fun h2 ↦ Q₁.rep_ne_zero (Prod.ext h1 h2)
          exact mul_right_cancel₀ h2 hsnd
        · exact mul_right_cancel₀ h1 hfst
      subst hu_eq
      rfl
    have hφ_range : Set.range φ = Sw0 := by
      ext P
      refine ⟨?_, fun hP ↦ ?_⟩
      · rintro ⟨p, rfl⟩
        exact hφ_mem p
      · obtain ⟨_, hne0, hneinf, hPw⟩ := hP
        obtain ⟨m, rfl⟩ := exists_ptSlash_eq_of_ne_ptInfty hneinf
        have hm0 : m ≠ 0 := fun hm0 ↦ hne0 (hm0 ▸ ptSlash_zero_eq_ptZero)
        let m₀ : K := b.repr m 0
        let m₁ : K := b.repr m 1
        have hm_sum : algebraMap K E m₀ + algebraMap K E m₁ * ξ = m := by
          have hs := (b.sum_repr m).symm
          rw [Fin.sum_univ_two, TauCeti.quadraticExtensionBasis_zero,
            TauCeti.quadraticExtensionBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one] at hs
          exact hs.symm
        have hm_ne : (m₀, m₁) ≠ (0, 0) := fun h ↦ by
          have h0 : m₀ = 0 := congrArg Prod.fst h
          have h1 : m₁ = 0 := congrArg Prod.snd h
          exact hm0 (by rw [← hm_sum, h0, h1, map_zero, zero_add, zero_mul])
        let Q : ℙ K (K × K) := mk K (m₀, m₁) hm_ne
        have hQ_wt : linearSetWeight K (LinearMap.graph f) Q = w := by
          rw [← linearSetWeight_iteratedLiftSubmodule_ptSlash hKE hξ f hm_ne, hm_sum, hPw]
        have hQ_mem : Q ∈ linearSet K (LinearMap.graph f) :=
          (linearSetWeight_pos_iff_mem_linearSet (LinearMap.graph f) Q).mp (by omega)
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hm_ne Q.rep_ne_zero).mp Q.mk_rep.symm
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hc
          exact hm_ne hc.symm
        let u : Kˣ := Units.mk0 c hc0
        refine ⟨⟨u, Q, hQ_mem, hQ_wt⟩, ?_⟩
        dsimp only [φ]
        rw [← hm_sum, ptSlash_inj]
        have hc1 : (u : K) * Q.rep.1 = m₀ := congrArg Prod.fst hc
        have hc2 : (u : K) * Q.rep.2 = m₁ := congrArg Prod.snd hc
        calc algebraMap K E (u : K) *
              (algebraMap K E Q.rep.1 + algebraMap K E Q.rep.2 * ξ)
            = algebraMap K E ((u : K) * Q.rep.1) +
                algebraMap K E ((u : K) * Q.rep.2) * ξ := by
              simp only [map_mul]; ring
          _ = algebraMap K E m₀ + algebraMap K E m₁ * ξ := by rw [hc1, hc2]
    have hSw0_card : Sw0.ncard = (Nat.card K - 1) * Qw.ncard := by
      rw [← hφ_range, ← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ,
        Nat.card_prod, Nat.card_units, Nat.card_coe_set_eq]
    have hSbd_card : Sbd.ncard = if w = t then 2 else 0 := by
      dsimp only [Sbd]
      split_ifs with hwt
      · exact Set.ncard_pair ptZero_ne_ptInfty
      · exact Set.ncard_empty _
    rw [show {P ∈ linearSet E U | linearSetWeight E U P = w} = Sw from rfl, hSw_eq,
      Set.ncard_union_eq hdisj (Set.toFinite Sbd) (Set.toFinite Sw0), hSbd_card, hSw0_card]

/-- Combined statement of the weight-distribution transfer theorem for $L_{K \times S_{f, \xi}}$:
rank, weights at $\langle(1, 0)\rangle_E$ and $\langle(0, 1)\rangle_E$, pointwise weight transfer
at $\langle(1, m_0 + m_1 \xi)\rangle_E$, and the weight enumerator identity
$W_{L_{K \times S_{f, \xi}}}(X) = 2 X^{[K : F]} + (|K| - 1)\,W_{L_f}(X)$. -/
theorem thm_bigfromsmall [Finite K] [Finite E] (hKE : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K) :
    let U := iteratedLiftSubmodule K f ξ
    Module.finrank F U = Module.finrank F E ∧
      (linearSetWeight E U (ptZero E) = Module.finrank F K ∧
        linearSetWeight E U (ptInfty E) = Module.finrank F K) ∧
      (∀ (m₀ m₁ : K) (hm : (m₀, m₁) ≠ (0, 0)),
        linearSetWeight E U (ptSlash (algebraMap K E m₀ + algebraMap K E m₁ * ξ)) =
          linearSetWeight K (LinearMap.graph f) (mk K (m₀, m₁) hm)) ∧
      linearSetWeightEnum E U =
        2 * Polynomial.X ^ Module.finrank F K +
          Polynomial.C (Nat.card K - 1) * linearSetWeightEnum K (LinearMap.graph f) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F K := Module.Finite.of_finite
  exact ⟨finrank_iteratedLiftSubmodule hKE hξ f,
    linearSetWeight_iteratedLiftSubmodule_ptZero_ptInfty hξ f,
    fun _ _ hm ↦ linearSetWeight_iteratedLiftSubmodule_ptSlash hKE hξ f hm,
    linearSetWeightEnum_iteratedLiftSubmodule hKE hξ f⟩

end BigFromSmall

/-! ### 2. Rank-4 Subline Lift and Universal Frobenius Witness -/

section RankFourExample

/-- General rank-$4$ weight distribution from lifting a subline-type linear set $L_f$ in
$\mathrm{PG}(1, q^2)$: $L_{K \times S_{f, \xi}}$ in $\mathrm{PG}(1, q^4)$ has rank $4$,
complementary weights $(2, 2)$, weight enumerator $2 X^2 + (q^2 - 1)(q + 1) X$, cardinality
$q^3 + q^2 - q + 1$, exactly $2$ points of weight $2$, and $(q^2 - 1)(q + 1)$ points of
weight $1$. -/
theorem linearSetWeightEnum_rankFourLift {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [Finite K] [Finite E] (hFK : Module.finrank F K = 2) (hKE : Module.finrank K E = 2)
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K)
    (hWf : linearSetWeightEnum K (LinearMap.graph f) =
      Polynomial.C (Nat.card F + 1) * Polynomial.X) :
    let U := iteratedLiftSubmodule K f ξ
    Module.finrank F U = 4 ∧
      HasComplementaryWeights E U ∧
      linearSetWeightEnum E U =
        2 * Polynomial.X ^ 2 +
          Polynomial.C ((Nat.card K - 1) * (Nat.card F + 1)) * Polynomial.X ∧
      (linearSet E U).ncard = Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F + 1 ∧
      {P ∈ linearSet E U | linearSetWeight E U P = 2}.ncard = 2 ∧
      {P ∈ linearSet E U | linearSetWeight E U P = 1}.ncard =
        (Nat.card K - 1) * (Nat.card F + 1) ∧
      (∀ P ∈ linearSet E U, linearSetWeight E U P = 1 ∨ linearSetWeight E U P = 2) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F K := Module.Finite.of_finite
  have _ : Module.Finite F (iteratedLiftSubmodule K f ξ) := Module.Finite.of_finite
  have hdimE : Module.finrank F E = 4 := by
    rw [← Module.finrank_mul_finrank F K E, hFK, hKE]
  have hdimU : Module.finrank F (iteratedLiftSubmodule K f ξ) = 4 :=
    (finrank_iteratedLiftSubmodule hKE hξ f).trans hdimE
  have hwt0 : linearSetWeight E (iteratedLiftSubmodule K f ξ) (ptZero E) = 2 := by
    rw [linearSetWeight_iteratedLiftSubmodule_ptZero, hFK]
  have hwtinf : linearSetWeight E (iteratedLiftSubmodule K f ξ) (ptInfty E) = 2 := by
    rw [linearSetWeight_iteratedLiftSubmodule_ptInfty hξ, hFK]
  have hmem0 : ptZero E ∈ linearSet E (iteratedLiftSubmodule K f ξ) :=
    (linearSetWeight_pos_iff_mem_linearSet _ _).mp (by omega)
  have hmeminf : ptInfty E ∈ linearSet E (iteratedLiftSubmodule K f ξ) :=
    (linearSetWeight_pos_iff_mem_linearSet _ _).mp (by omega)
  have hcomp : HasComplementaryWeights E (iteratedLiftSubmodule K f ξ) :=
    (hasComplementaryWeights_iff E).mpr
      ⟨ptZero E, ptInfty E, hmem0, hmeminf, ptZero_ne_ptInfty, by omega⟩
  have hWE : linearSetWeightEnum E (iteratedLiftSubmodule K f ξ) =
      2 * Polynomial.X ^ 2 + Polynomial.C ((Nat.card K - 1) * (Nat.card F + 1)) * Polynomial.X := by
    rw [linearSetWeightEnum_iteratedLiftSubmodule hKE hξ f, hFK, hWf, ← mul_assoc, ← map_mul]
  have hcardK : Nat.card K = Nat.card F ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), hFK]
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hcardU : (linearSet E (iteratedLiftSubmodule K f ξ)).ncard =
      Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F + 1 := by
    have hev := eval_one_linearSetWeightEnum (E := E) (iteratedLiftSubmodule K f ξ)
    rw [hWE] at hev
    simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, one_pow, mul_one, eval_C] at hev
    rw [hcardK] at hev
    zify [hq2, show Nat.card F ≤ Nat.card F ^ 3 + Nat.card F ^ 2 by nlinarith,
      show 1 ≤ Nat.card F ^ 2 by nlinarith] at hev ⊢
    linarith
  have hw2 : {P ∈ linearSet E (iteratedLiftSubmodule K f ξ) |
      linearSetWeight E (iteratedLiftSubmodule K f ξ) P = 2}.ncard = 2 := by
    have hcoeff := congrArg (fun p : ℕ[X] ↦ p.coeff 2) hWE
    rw [coeff_linearSetWeightEnum, coeff_add, coeff_ofNat_mul, coeff_X_pow,
      coeff_C_mul_X] at hcoeff
    simpa using hcoeff
  have hw1 : {P ∈ linearSet E (iteratedLiftSubmodule K f ξ) |
      linearSetWeight E (iteratedLiftSubmodule K f ξ) P = 1}.ncard =
      (Nat.card K - 1) * (Nat.card F + 1) := by
    have hcoeff := congrArg (fun p : ℕ[X] ↦ p.coeff 1) hWE
    rw [coeff_linearSetWeightEnum, coeff_add, coeff_ofNat_mul, coeff_X_pow,
      coeff_C_mul_X] at hcoeff
    simpa using hcoeff
  have hweights : ∀ P ∈ linearSet E (iteratedLiftSubmodule K f ξ),
      linearSetWeight E (iteratedLiftSubmodule K f ξ) P = 1 ∨
        linearSetWeight E (iteratedLiftSubmodule K f ξ) P = 2 := by
    intro P hP
    set w := linearSetWeight E (iteratedLiftSubmodule K f ξ) P
    have hw_pos : 0 < w := (linearSetWeight_pos_iff_mem_linearSet _ _).mpr hP
    by_contra hnot
    push Not at hnot
    have hcoeff := congrArg (fun p : ℕ[X] ↦ p.coeff w) hWE
    rw [coeff_linearSetWeightEnum, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul_X,
      ite_eq_right hw_pos.ne', ite_eq_right hnot.2, ite_eq_right hnot.1, mul_zero,
      add_zero] at hcoeff
    have hfin_set : {Q ∈ linearSet E (iteratedLiftSubmodule K f ξ) |
        linearSetWeight E (iteratedLiftSubmodule K f ξ) Q = w}.Finite :=
      (Set.toFinite _).subset fun _ h ↦ h.1
    have hemp := (Set.ncard_eq_zero hfin_set).mp hcoeff
    have hPin : P ∈ {Q ∈ linearSet E (iteratedLiftSubmodule K f ξ) |
        linearSetWeight E (iteratedLiftSubmodule K f ξ) Q = w} := ⟨hP, rfl⟩
    rw [hemp] at hPin
    exact hPin
  exact ⟨hdimU, hcomp, hWE, hcardU, hw2, hw1, hweights⟩

/-- Over any finite field $F$ and quadratic extension $K / F$, the $q$-power Frobenius endomorphism
$f(x) = x^{|F|}$ defines an $F$-subline $L_f \subseteq \mathrm{PG}(1, K)$ avoiding both
$\langle(1, 0)\rangle_K$ and $\langle(0, 1)\rangle_K$, with weight $1$ at every point, total size
$|F| + 1$, and weight enumerator $(|F| + 1) X$. -/
theorem frobeniusLinearMap_quadratic_weightEnum {F K : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] (hFK : Module.finrank F K = 2) :
    let f := FiniteField.frobeniusLinearMap F K
    ptZero K ∉ linearSet K (LinearMap.graph f) ∧
      ptInfty K ∉ linearSet K (LinearMap.graph f) ∧
      (∀ P ∈ linearSet K (LinearMap.graph f), linearSetWeight K (LinearMap.graph f) P = 1) ∧
      (linearSet K (LinearMap.graph f)).ncard = Nat.card F + 1 ∧
      linearSetWeightEnum K (LinearMap.graph f) = Polynomial.C (Nat.card F + 1) * Polynomial.X := by
  let f := FiniteField.frobeniusLinearMap F K
  have hfdFK : Module.Finite F K := Module.Finite.of_finite
  have hG_fin : Module.Finite F (LinearMap.graph f) := Module.Finite.of_finite
  have hnot0 : ptZero K ∉ linearSet K (LinearMap.graph f) := by
    rw [ptZero_def, mk_mem_linearSet_iff]
    rintro ⟨c, hc0, hmem⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, LinearMap.mem_graph_iff] at hmem
    dsimp only [f] at hmem
    rw [FiniteField.frobeniusLinearMap_apply] at hmem
    exact hc0 (eq_zero_of_pow_eq_zero hmem.symm)
  have hnotinf : ptInfty K ∉ linearSet K (LinearMap.graph f) := by
    rw [ptInfty_def]
    exact mk_zero_one_notMem_linearSet_graph f
  have hwt1 : ∀ P ∈ linearSet K (LinearMap.graph f),
      linearSetWeight K (LinearMap.graph f) P = 1 := by
    intro P hP
    have hP_ne_inf : P ≠ ptInfty K := fun h ↦ hnotinf (h ▸ hP)
    obtain ⟨d, rfl⟩ := exists_ptSlash_eq_of_ne_ptInfty hP_ne_inf
    rw [ptSlash_def] at hP ⊢
    obtain ⟨x₀, hx₀, hdiv⟩ := (mk_one_mem_linearSet_graph_iff f d).mp hP
    have hd_eq : f x₀ = d * x₀ := by rw [← hdiv, div_mul_cancel₀ _ hx₀]
    rw [linearSetWeight_graph_mk_one]
    have hker : LinearMap.ker (f - d • (LinearMap.id : K →ₗ[F] K)) = Submodule.span F {x₀} := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, sub_eq_zero, Submodule.mem_span_singleton]
      have hfx₀ : x₀ ^ Fintype.card F = d * x₀ := by
        dsimp only [f] at hd_eq
        rwa [FiniteField.frobeniusLinearMap_apply] at hd_eq
      have hd0 : d ≠ 0 := by
        intro hd0
        rw [hd0, zero_mul] at hfx₀
        exact hx₀ (eq_zero_of_pow_eq_zero hfx₀)
      refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · dsimp only [f] at hx
        rw [FiniteField.frobeniusLinearMap_apply] at hx
        have hpow : (x / x₀) ^ Nat.card F ^ 1 = x / x₀ := by
          rw [pow_one, Nat.card_eq_fintype_card, div_pow, hx, hfx₀, mul_div_mul_left _ _ hd0]
        have hmemF : x / x₀ ∈ (⊥ : IntermediateField F K) := by
          rw [← IntermediateField.frobeniusPow_one F K, IntermediateField.mem_frobeniusPow]
          exact hpow
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmemF
        exact ⟨c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hx₀]⟩
      · dsimp only [f]
        rw [FiniteField.frobeniusLinearMap_apply, ← hc, Algebra.smul_def, mul_pow, ← map_pow,
          FiniteField.pow_card, hfx₀]
        ring
    rw [hker, finrank_span_singleton hx₀]
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hcard : (linearSet K (LinearMap.graph f)).ncard = Nat.card F + 1 := by
    let _ : Fintype (linearSet K (LinearMap.graph f)) := Fintype.ofFinite _
    have hsum := sum_pow_linearSetWeight_sub_one (E := K) (LinearMap.graph f)
    have hcongr : ∑ P ∈ (linearSet K (LinearMap.graph f)).toFinset,
        (Nat.card F ^ linearSetWeight K (LinearMap.graph f) P - 1) =
        ∑ _P ∈ (linearSet K (LinearMap.graph f)).toFinset, (Nat.card F - 1) := by
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [hwt1 P (Set.mem_toFinset.mp hP), pow_one]
    rw [hcongr, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card' (linearSet K (LinearMap.graph f)),
      finrank_linearMap_graph, hFK] at hsum
    have hmul : (linearSet K (LinearMap.graph f)).ncard * (Nat.card F - 1) =
        (Nat.card F + 1) * (Nat.card F - 1) := by
      zify [show 1 ≤ Nat.card F by omega, show 1 ≤ Nat.card F ^ 2 by nlinarith] at hsum ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq) hmul
  have hW : linearSetWeightEnum K (LinearMap.graph f) =
      Polynomial.C (Nat.card F + 1) * Polynomial.X := by
    ext w
    rw [coeff_linearSetWeightEnum, coeff_C_mul_X]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · rw [ite_eq_right hw0]
      by_cases hw1 : w = 1
      · subst hw1
        have hset : {P ∈ linearSet K (LinearMap.graph f) |
            linearSetWeight K (LinearMap.graph f) P = 1} = linearSet K (LinearMap.graph f) := by
          ext P
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
          exact hwt1 P
        rw [ite_eq_left rfl, hset, hcard]
      · rw [ite_eq_right hw1]
        have hsub_fin : {P ∈ linearSet K (LinearMap.graph f) |
            linearSetWeight K (LinearMap.graph f) P = w}.Finite :=
          (Set.toFinite _).subset fun _ h ↦ h.1
        rw [Set.ncard_eq_zero hsub_fin, Set.eq_empty_iff_forall_notMem]
        rintro P ⟨hP, hPw⟩
        exact hw1 ((hwt1 P hP).symm.trans hPw).symm
  exact ⟨hnot0, hnotinf, hwt1, hcard, hW⟩

/-- Existence of the rank-$4$ linear set in $\mathrm{PG}(1, q^4)$ over any finite field $F$,
constructed by lifting the Frobenius subline $x \mapsto x^{|F|}$ in $\mathrm{PG}(1, q^2)$. -/
theorem exists_rankFourLift_frobenius (F : Type u) [Field F] [Finite F] :
    ∃ (K E : Type u) (_ : Field K) (_ : Finite K) (_ : Field E) (_ : Finite E)
      (_ : Algebra F K) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower F K E)
      (f : K →ₗ[F] K) (ξ : E),
      Module.finrank F K = 2 ∧
      Module.finrank K E = 2 ∧
      ξ ∉ Set.range (algebraMap K E) ∧
      ptZero K ∉ linearSet K (LinearMap.graph f) ∧
      ptInfty K ∉ linearSet K (LinearMap.graph f) ∧
      linearSetWeightEnum K (LinearMap.graph f) = Polynomial.C (Nat.card F + 1) * Polynomial.X ∧
      linearSetWeightEnum E (iteratedLiftSubmodule K f ξ) =
        2 * Polynomial.X ^ 2 +
          Polynomial.C ((Nat.card K - 1) * (Nat.card F + 1)) * Polynomial.X ∧
      (linearSet E (iteratedLiftSubmodule K f ξ)).ncard =
        Nat.card F ^ 3 + Nat.card F ^ 2 - Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨K, _, _, _, hFK⟩ := FiniteField.exists_finiteField_extension F (n := 2) (by omega)
  obtain ⟨E, _, _, _, hKE⟩ := FiniteField.exists_finiteField_extension K (n := 2) (by omega)
  let _ : Algebra F E := Algebra.compHom E (algebraMap F K)
  have _ : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hquad : Algebra.IsQuadraticExtension K E := ⟨hKE⟩
  obtain ⟨ξ, hξ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K E
  let f := FiniteField.frobeniusLinearMap F K
  obtain ⟨hnot0, hnotinf, _, _, hWf⟩ := frobeniusLinearMap_quadratic_weightEnum hFK
  obtain ⟨_, _, hWE, hcardU, _, _, _⟩ := linearSetWeightEnum_rankFourLift hFK hKE hξ f hWf
  exact ⟨K, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, ξ, hFK, hKE, hξ, hnot0, hnotinf, hWf, hWE,
    hcardU⟩

/-- Concrete $\mathbb{F}_2$-witness of the rank-$4$ example inside $\mathrm{PG}(1, 2^4)$,
having weight enumerator $2 X^2 + 9 X$ and size $2^3 + 2^2 - 2 + 1 = 11$. -/
theorem rankFourLift_zmod_two_witness :
    let E := GaloisField 2 4
    let K := IntermediateField.frobeniusPow (ZMod 2) E 2
    ∃ (f : ↥K →ₗ[ZMod 2] ↥K) (ξ : E),
      ξ ∉ Set.range (algebraMap ↥K E) ∧
      ptZero ↥K ∉ linearSet ↥K (LinearMap.graph f) ∧
      linearSetWeightEnum E (iteratedLiftSubmodule ↥K f ξ) =
        2 * Polynomial.X ^ 2 + Polynomial.C 9 * Polynomial.X ∧
      (linearSet E (iteratedLiftSubmodule ↥K f ξ)).ncard = 11 := by
  let E := GaloisField 2 4
  let K := IntermediateField.frobeniusPow (ZMod 2) E 2
  have hFE : Module.finrank (ZMod 2) E = 4 := GaloisField.finrank 2 (by decide)
  have hFK : Module.finrank (ZMod 2) ↥K = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hFE]; decide)
  have hKE : Module.finrank ↥K E = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) ↥K E
    rw [hFK, hFE] at hmul
    omega
  have hquad : Algebra.IsQuadraticExtension ↥K E := ⟨hKE⟩
  obtain ⟨ξ, hξ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap ↥K E
  let f := FiniteField.frobeniusLinearMap (ZMod 2) ↥K
  obtain ⟨hnot0, _, _, _, hWf⟩ := frobeniusLinearMap_quadratic_weightEnum hFK
  obtain ⟨_, _, hWE, hcardU, _, _, _⟩ := linearSetWeightEnum_rankFourLift hFK hKE hξ f hWf
  have hcardK : Nat.card ↥K = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥K), hFK, Nat.card_zmod]
    norm_num
  rw [hcardK] at hWE
  rw [Nat.card_zmod] at hWE hcardU
  norm_num at hWE hcardU
  exact ⟨f, ξ, hξ, hnot0, hWE, hcardU⟩

end RankFourExample

/-! ### 3. Iterated Tower Construction -/

section IteratedTower

private lemma exists_two_notMem_linearSet {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E]
    (U : Submodule F (E × E)) (hU : Module.finrank F U = Module.finrank F E) :
    ∃ P₀ P₁ : ℙ E (E × E), P₁ ≠ P₀ ∧ P₀ ∉ linearSet E U ∧ P₁ ∉ linearSet E U := by
  classical
  let q := Nat.card F
  let d := Module.finrank F E
  have hq : 2 ≤ q := Finite.one_lt_card
  have hsum_le : (linearSet E U).ncard ≤ ∑ i ∈ Finset.range d, q ^ i := by
    simpa [hU] using ncard_linearSet_le_sum_pow (E := E) U
  have hgeom : (q - 1) * ∑ i ∈ Finset.range d, q ^ i = q ^ d - 1 := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow d q (by omega)]
    rw [mul_comm, geom_sum_mul]
  have hle_sub : (linearSet E U).ncard ≤ q ^ d - 1 := by
    have h1 : 1 * ∑ i ∈ Finset.range d, q ^ i ≤ (q - 1) * ∑ i ∈ Finset.range d, q ^ i :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcard_univ : (Set.univ : Set (ℙ E (E × E))).ncard = q ^ d + 1 := by
    rw [ncard_univ_eq_qSum, Module.finrank_prod, Module.finrank_self, qSum_succ, qSum_one,
      pow_one, add_comm, Module.natCard_eq_pow_finrank (K := F) (V := E)]
  have hpow_pos : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hcomp_card : 2 ≤ ((linearSet E U)ᶜ : Set (ℙ E (E × E))).ncard := by
    have hunion : (Set.univ : Set (ℙ E (E × E))) = linearSet E U ∪ (linearSet E U)ᶜ :=
      (Set.union_compl_self _).symm
    have hle := Set.ncard_union_le (linearSet E U) (linearSet E U)ᶜ
    rw [← hunion, hcard_univ] at hle
    omega
  obtain ⟨P₀, hP₀, P₁, hP₁, hne⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < ((linearSet E U)ᶜ).ncard)
  exact ⟨P₀, P₁, hne.symm, hP₀, hP₁⟩

private lemma exists_graph_eq_weightEnum {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E]
    (U : Submodule F (E × E)) (hU : Module.finrank F U = Module.finrank F E) :
    ∃ g : E →ₗ[F] E,
      Module.finrank F (LinearMap.graph g) = Module.finrank F E ∧
      ptInfty E ∉ linearSet E (LinearMap.graph g) ∧
      ptZero E ∉ linearSet E (LinearMap.graph g) ∧
      linearSetWeightEnum E (LinearMap.graph g) = linearSetWeightEnum E U ∧
      (linearSet E (LinearMap.graph g)).ncard = (linearSet E U).ncard := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  obtain ⟨P₀, P₁, hne, hP₀, hP₁⟩ := exists_two_notMem_linearSet U hU
  obtain ⟨e, g, _, he1, hgraph⟩ := exists_linearEquiv_eq_graph_of_notMem
    (by rw [Module.finrank_prod, Module.finrank_self]) hU hP₀ hne
  have hnot0 : ptZero E ∉ linearSet E (LinearMap.graph g) := by
    rw [ptZero_def, ← he1, ← hgraph, ← linearSet_map_linearEquiv]
    exact fun h ↦ hP₁ ((mapEquiv e).injective.mem_set_image.mp h)
  have hWE : linearSetWeightEnum E (LinearMap.graph g) = linearSetWeightEnum E U := by
    rw [← hgraph]
    exact linearSetWeightEnum_map_linearEquiv e U
  have hcard : (linearSet E (LinearMap.graph g)).ncard = (linearSet E U).ncard := by
    rw [← eval_one_linearSetWeightEnum, ← eval_one_linearSetWeightEnum, hWE]
  exact ⟨g, finrank_linearMap_graph g, ptInfty_def E ▸ mk_zero_one_notMem_linearSet_graph g,
    hnot0, hWE, hcard⟩

private lemma linearSetWeightEnum_map_algEquiv {F L₁ L₂ : Type*} [Field F] [Field L₁] [Field L₂]
    [Finite L₁] [Finite L₂] [Algebra F L₁] [Algebra F L₂] (σ : L₁ ≃ₐ[F] L₂)
    (U : Submodule F (L₁ × L₁)) :
    let eF : (L₁ × L₁) ≃ₗ[F] (L₂ × L₂) := σ.toLinearEquiv.prodCongr σ.toLinearEquiv
    let U' := U.map eF.toLinearMap
    Module.finrank F U' = Module.finrank F U ∧
      linearSetWeightEnum L₂ U' = linearSetWeightEnum L₁ U := by
  classical
  let τ : L₂ →+* L₁ := σ.symm.toRingEquiv.toRingHom
  have _ : RingHomInvPair σ.toRingEquiv.toRingHom τ :=
    ⟨RingHom.ext fun x ↦ σ.symm_apply_apply x, RingHom.ext fun x ↦ σ.apply_symm_apply x⟩
  have _ : RingHomInvPair τ σ.toRingEquiv.toRingHom :=
    ⟨RingHom.ext fun x ↦ σ.apply_symm_apply x, RingHom.ext fun x ↦ σ.symm_apply_apply x⟩
  let eσ : (L₁ × L₁) ≃ₛₗ[σ.toRingEquiv.toRingHom] (L₂ × L₂) :=
    { toFun := fun p ↦ (σ p.1, σ p.2)
      invFun := fun q ↦ (σ.symm q.1, σ.symm q.2)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (σ.symm_apply_apply x) (σ.symm_apply_apply y)
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (σ.apply_symm_apply x) (σ.apply_symm_apply y)
      map_add' := fun _ _ ↦ Prod.ext (map_add σ _ _) (map_add σ _ _)
      map_smul' := fun c _ ↦ Prod.ext (map_mul σ c _) (map_mul σ c _) }
  let eF : (L₁ × L₁) ≃ₗ[F] (L₂ × L₂) := σ.toLinearEquiv.prodCongr σ.toLinearEquiv
  have heF_eq : ∀ p : L₁ × L₁, eF p = eσ p := fun _ ↦ rfl
  let U' := U.map eF.toLinearMap
  have hdim : Module.finrank F U' = Module.finrank F U := LinearEquiv.finrank_map_eq eF U
  let P_eq : ℙ L₁ (L₁ × L₁) ≃ ℙ L₂ (L₂ × L₂) := semilinearMapEquiv eσ
  have himg : P_eq '' linearSet L₁ U = linearSet L₂ U' := by
    ext Q
    refine ⟨?_, ?_⟩
    · rintro ⟨P, ⟨u, hu, hu0, rfl⟩, rfl⟩
      have hu' : eσ u ≠ 0 := map_zero eσ ▸ eσ.injective.ne hu0
      exact ⟨eσ u, ⟨u, hu, (heF_eq u).symm⟩, hu', (semilinearMapEquiv_mk eσ u hu0).symm⟩
    · rintro ⟨v, ⟨u, hu, huv⟩, hv0, rfl⟩
      have hu0 : u ≠ 0 := fun h ↦ hv0 (by rw [← huv, h, map_zero])
      refine ⟨mk L₁ u hu0, ⟨u, hu, hu0, rfl⟩, ?_⟩
      rw [semilinearMapEquiv_mk]
      exact (mk_eq_mk_iff' L₂ _ _ _ _).mpr ⟨1, by rw [one_smul, ← heF_eq]; exact huv.symm⟩
  have hwt : ∀ P : ℙ L₁ (L₁ × L₁), linearSetWeight L₂ U' (P_eq P) = linearSetWeight L₁ U P := by
    intro P
    induction P using Projectivization.ind with | h v hv =>
    have hv' : eσ v ≠ 0 := map_zero eσ ▸ eσ.injective.ne hv
    rw [semilinearMapEquiv_mk, linearSetWeight_mk, linearSetWeight_mk]
    let eSub : ↥(((L₁ ∙ v).restrictScalars F) ⊓ U) ≃ₗ[F]
        ↥(((L₂ ∙ eσ v).restrictScalars F) ⊓ U') :=
      { toFun := fun p ↦ ⟨eF p.1, ⟨by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.2.1
          change eσ p.1 ∈ L₂ ∙ eσ v
          rw [Submodule.mem_span_singleton]
          exact ⟨σ c, by rw [← hc, eσ.map_smulₛₗ]; rfl⟩,
          Submodule.mem_map_of_mem p.2.2⟩⟩
        invFun := fun q ↦ ⟨eF.symm q.1, ⟨by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp q.2.1
          change eσ.symm q.1 ∈ L₁ ∙ v
          rw [Submodule.mem_span_singleton]
          exact ⟨σ.symm c, by
            change σ.symm c • v = eσ.symm q.1
            have h1 : eσ.symm (c • eσ v) = eσ.symm q.1 := congrArg eσ.symm hc
            rw [eσ.symm.map_smulₛₗ, eσ.symm_apply_apply] at h1
            exact h1⟩,
          by
            obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp q.2.2
            rw [← huv]
            change eF.symm (eF u) ∈ U
            rw [eF.symm_apply_apply]
            exact hu⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add eF _ _)
        map_smul' := fun c _ ↦ Subtype.ext (map_smul eF c _)
        left_inv := fun _ ↦ Subtype.ext (eF.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (eF.apply_symm_apply _) }
    exact eSub.finrank_eq.symm
  have hWE : linearSetWeightEnum L₂ U' = linearSetWeightEnum L₁ U := by
    rw [linearSetWeightEnum_def, linearSetWeightEnum_def]
    refine Finset.sum_bij (fun Q _ ↦ P_eq.symm Q) ?_ ?_ ?_ ?_
    · intro Q hQ
      rw [Set.Finite.mem_toFinset, ← himg] at hQ
      obtain ⟨P, hPU, rfl⟩ := hQ
      simpa only [Equiv.symm_apply_apply, Set.Finite.mem_toFinset] using hPU
    · intro _ _ _ _ h
      exact P_eq.symm.injective h
    · intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      refine ⟨P_eq P, (Set.Finite.mem_toFinset _).mpr ?_, P_eq.symm_apply_apply P⟩
      rw [← himg]
      exact Set.mem_image_of_mem _ hP
    · intro Q hQ
      rw [Set.Finite.mem_toFinset, ← himg] at hQ
      obtain ⟨P, _, rfl⟩ := hQ
      rw [Equiv.symm_apply_apply, hwt]
  exact ⟨hdim, hWE⟩

private lemma iteratedLift_step {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {m n : ℕ} (hFE : Module.finrank F E = 2 ^ m) (hn : n + 1 < m)
    (U : Submodule F (↥(IntermediateField.frobeniusPow F E (2 ^ (n + 1))) ×
        ↥(IntermediateField.frobeniusPow F E (2 ^ (n + 1)))))
    (hU : Module.finrank F U = 2 ^ (n + 1)) :
    ∃ U' : Submodule F (↥(IntermediateField.frobeniusPow F E (2 ^ (n + 2))) ×
        ↥(IntermediateField.frobeniusPow F E (2 ^ (n + 2)))),
      Module.finrank F U' = 2 ^ (n + 2) ∧
      linearSetWeightEnum ↥(IntermediateField.frobeniusPow F E (2 ^ (n + 2))) U' =
        2 * Polynomial.X ^ (2 ^ (n + 1)) +
          Polynomial.C (Nat.card F ^ 2 ^ (n + 1) - 1) *
            linearSetWeightEnum ↥(IntermediateField.frobeniusPow F E (2 ^ (n + 1))) U := by
  let K₁ := IntermediateField.frobeniusPow F E (2 ^ (n + 1))
  let K₂ := IntermediateField.frobeniusPow F E (2 ^ (n + 2))
  have hdvd₁ : 2 ^ (n + 1) ∣ Module.finrank F E := by
    rw [hFE]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hdvd₂ : 2 ^ (n + 2) ∣ Module.finrank F E := by
    rw [hFE]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hK₁_dim : Module.finrank F ↥K₁ = 2 ^ (n + 1) :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd₁
  have hK₂_dim : Module.finrank F ↥K₂ = 2 ^ (n + 2) :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd₂
  obtain ⟨f, _, _, _, hWf, _⟩ := exists_graph_eq_weightEnum U (hU.trans hK₁_dim.symm)
  have hle : K₁ ≤ K₂ :=
    IntermediateField.frobeniusPow_le_of_dvd ⟨2, by rw [pow_succ]⟩
  let _ : Algebra ↥K₁ ↥K₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower F ↥K₁ ↥K₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((IntermediateField.inclusion hle).commutes c).symm
  have _ : Module.Finite F ↥K₁ := Module.Finite.of_finite
  have _ : Module.Finite ↥K₁ ↥K₂ := Module.Finite.of_finite
  have hK₁K₂ : Module.finrank ↥K₁ ↥K₂ = 2 := by
    have hmul := Module.finrank_mul_finrank F ↥K₁ ↥K₂
    rw [hK₁_dim, hK₂_dim, pow_succ 2 (n + 1)] at hmul
    exact mul_left_cancel₀ (pow_ne_zero (n + 1) (by omega)) hmul
  have hquad : Algebra.IsQuadraticExtension ↥K₁ ↥K₂ := ⟨hK₁K₂⟩
  obtain ⟨ξ, hξ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap ↥K₁ ↥K₂
  let U' := iteratedLiftSubmodule ↥K₁ f ξ
  refine ⟨U', (finrank_iteratedLiftSubmodule hK₁K₂ hξ f).trans hK₂_dim, ?_⟩
  rw [linearSetWeightEnum_iteratedLiftSubmodule hK₁K₂ hξ f, hK₁_dim, hWf,
    Module.natCard_eq_pow_finrank (K := F) (V := ↥K₁), hK₁_dim]

/-- **Iterated tower construction**: over any finite field $F$ and from any rank-$2$ $F$-linear
set $L_{U_0}$ in $\mathrm{PG}(1, K_0)$ ($[K_0 : F] = 2$), for every $m \ge 1$ there exists an
extension $E / F$ of degree $2^m$ and a rank-$2^m$ submodule $U \le_F E \times E$ whose weight
enumerator and cardinality satisfy the iterated recurrence formulas. -/
theorem exists_iteratedLinearSet {F : Type u} {K₀ : Type v} [Field F] [Finite F]
    [Field K₀] [Finite K₀] [Algebra F K₀] (hK₀ : Module.finrank F K₀ = 2)
    {U₀ : Submodule F (K₀ × K₀)} (hU₀ : Module.finrank F U₀ = 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E)
      (U : Submodule F (E × E)),
      Module.finrank F E = 2 ^ m ∧
      Module.finrank F U = 2 ^ m ∧
      linearSetWeightEnum E U =
        (∑ k ∈ Finset.Ico 1 m,
          2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1)) *
            Polynomial.X ^ 2 ^ k) +
          Polynomial.C (∏ i ∈ Finset.Ico 1 m, (Nat.card F ^ 2 ^ i - 1)) *
            linearSetWeightEnum K₀ U₀ ∧
      (linearSet E U).ncard =
        (linearSet K₀ U₀).ncard * (∏ i ∈ Finset.Ico 1 m, (Nat.card F ^ 2 ^ i - 1)) +
          2 * ∑ k ∈ Finset.Ico 1 m, ∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1) := by
  classical
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  obtain ⟨E, instF_E, instFT_E, instA_E, hFE⟩ :=
    FiniteField.exists_finiteField_extension F (n := 2 ^ m) h2m_pos
  have instFin_E : Finite E := inferInstance
  let K : ℕ → IntermediateField F E := fun n ↦ IntermediateField.frobeniusPow F E (2 ^ (n + 1))
  have hbuild : ∀ n, n < m →
      ∃ U_n : Submodule F (↥(K n) × ↥(K n)),
        Module.finrank F U_n = 2 ^ (n + 1) ∧
        linearSetWeightEnum ↥(K n) U_n =
          (∑ k ∈ Finset.Ico 1 (n + 1),
            2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) (n + 1), (Nat.card F ^ 2 ^ i - 1)) *
              Polynomial.X ^ 2 ^ k) +
            Polynomial.C (∏ i ∈ Finset.Ico 1 (n + 1), (Nat.card F ^ 2 ^ i - 1)) *
              linearSetWeightEnum K₀ U₀ := by
    intro n
    induction n with
    | zero =>
      intro _
      have hdvd0 : 2 ^ 1 ∣ Module.finrank F E := by
        rw [hFE]
        exact Nat.pow_dvd_pow 2 hm
      have hK0_dim : Module.finrank F ↥(K 0) = 2 :=
        IntermediateField.finrank_frobeniusPow_of_dvd hdvd0
      obtain ⟨p, _⟩ := CharP.exists F
      have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
      have _ : NeZero 2 := ⟨by omega⟩
      let σ : K₀ ≃ₐ[F] ↥(K 0) :=
        (FiniteField.algEquivExtension F p 2 K₀ hK₀).trans
          (FiniteField.algEquivExtension F p 2 ↥(K 0) hK0_dim).symm
      let eF : (K₀ × K₀) ≃ₗ[F] (↥(K 0) × ↥(K 0)) :=
        σ.toLinearEquiv.prodCongr σ.toLinearEquiv
      obtain ⟨hdim, hWE⟩ := linearSetWeightEnum_map_algEquiv σ U₀
      refine ⟨U₀.map eF.toLinearMap, hdim.trans hU₀, ?_⟩
      have hico : Finset.Ico 1 (0 + 1) = ∅ := by
        ext x
        simp
      rw [hico, Finset.sum_empty, Finset.prod_empty, map_one, zero_add, one_mul]
      exact hWE
    | succ n ih =>
      intro hn
      obtain ⟨U_n, hU_n_dim, hU_n_WE⟩ := ih (by omega)
      obtain ⟨U_next, hU_next_dim, hU_next_WE⟩ := iteratedLift_step hFE hn U_n hU_n_dim
      refine ⟨U_next, hU_next_dim, ?_⟩
      rw [hU_next_WE, hU_n_WE, mul_add, ← mul_assoc, ← map_mul, Finset.mul_sum]
      have hprod_mul : (Nat.card F ^ 2 ^ (n + 1) - 1) *
          ∏ i ∈ Finset.Ico 1 (n + 1), (Nat.card F ^ 2 ^ i - 1) =
          ∏ i ∈ Finset.Ico 1 (n + 2), (Nat.card F ^ 2 ^ i - 1) := by
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), mul_comm]
      have hsum_step :
          2 * Polynomial.X ^ 2 ^ (n + 1) +
            ∑ k ∈ Finset.Ico 1 (n + 1),
              Polynomial.C (Nat.card F ^ 2 ^ (n + 1) - 1) *
                (2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) (n + 1), (Nat.card F ^ 2 ^ i - 1)) *
                  Polynomial.X ^ 2 ^ k) =
          ∑ k ∈ Finset.Ico 1 (n + 2),
            2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) (n + 2), (Nat.card F ^ 2 ^ i - 1)) *
              Polynomial.X ^ 2 ^ k := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
        have htop : Finset.Ico (n + 1 + 1) (n + 2) = ∅ := by
          ext x
          simp
        rw [htop, Finset.prod_empty, map_one, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k + 1 ≤ n + 1 := (Finset.mem_Ico.mp hk).2
        have hprod_k :
            (Nat.card F ^ 2 ^ (n + 1) - 1) *
              ∏ i ∈ Finset.Ico (k + 1) (n + 1), (Nat.card F ^ 2 ^ i - 1) =
            ∏ i ∈ Finset.Ico (k + 1) (n + 2), (Nat.card F ^ 2 ^ i - 1) := by
          rw [Finset.prod_Ico_succ_top hk_le, mul_comm]
        calc Polynomial.C (Nat.card F ^ 2 ^ (n + 1) - 1) *
              (2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) (n + 1), (Nat.card F ^ 2 ^ i - 1)) *
                Polynomial.X ^ 2 ^ k)
            = 2 * (Polynomial.C (Nat.card F ^ 2 ^ (n + 1) - 1) *
                Polynomial.C (∏ i ∈ Finset.Ico (k + 1) (n + 1), (Nat.card F ^ 2 ^ i - 1))) *
                Polynomial.X ^ 2 ^ k := by ring
          _ = 2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) (n + 2), (Nat.card F ^ 2 ^ i - 1)) *
                Polynomial.X ^ 2 ^ k := by rw [← map_mul, hprod_k]
      rw [hprod_mul, ← add_assoc, hsum_step]
  obtain ⟨U_top, hU_top_dim, hU_top_WE⟩ := hbuild (m - 1) (by omega)
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hK_top : K (m - 1) = ⊤ := by
    dsimp only [K]
    rw [hm_eq, ← hFE, ← IntermediateField.finrank_top' (F := F) (E := E)]
    exact IntermediateField.frobeniusPow_finrank (⊤ : IntermediateField F E)
  let σTop : ↥(K (m - 1)) ≃ₐ[F] E :=
    (IntermediateField.equivOfEq hK_top).trans IntermediateField.topEquiv
  let eTop : (↥(K (m - 1)) × ↥(K (m - 1))) ≃ₗ[F] (E × E) :=
    σTop.toLinearEquiv.prodCongr σTop.toLinearEquiv
  let U : Submodule F (E × E) := U_top.map eTop.toLinearMap
  obtain ⟨hdim_final, hWE_final⟩ := linearSetWeightEnum_map_algEquiv σTop U_top
  have hWE : linearSetWeightEnum E U =
      (∑ k ∈ Finset.Ico 1 m,
        2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1)) *
          Polynomial.X ^ 2 ^ k) +
        Polynomial.C (∏ i ∈ Finset.Ico 1 m, (Nat.card F ^ 2 ^ i - 1)) *
          linearSetWeightEnum K₀ U₀ := by
    rw [show U = U_top.map eTop.toLinearMap from rfl, hWE_final, hU_top_WE, hm_eq]
  have hcard : (linearSet E U).ncard =
      (linearSet K₀ U₀).ncard * (∏ i ∈ Finset.Ico 1 m, (Nat.card F ^ 2 ^ i - 1)) +
        2 * ∑ k ∈ Finset.Ico 1 m, ∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1) := by
    have hev := eval_one_linearSetWeightEnum (E := E) U
    rw [hWE, eval_add, eval_mul, eval_C, eval_one_linearSetWeightEnum,
      ← Polynomial.coe_evalRingHom 1, map_sum] at hev
    have hsum_ev : ∑ k ∈ Finset.Ico 1 m, Polynomial.evalRingHom 1
          (2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1)) *
            Polynomial.X ^ 2 ^ k) =
        2 * ∑ k ∈ Finset.Ico 1 m, ∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, eval_mul, eval_mul, eval_ofNat, eval_C, eval_pow, eval_X,
        one_pow, mul_one]
    rw [hsum_ev] at hev
    rw [← hev]
    ring
  exact ⟨E, instF_E, instFin_E, instA_E, U, hFE, hdim_final.trans
    (by rw [hU_top_dim, hm_eq]), hWE, hcard⟩

/-- Companion graph form of `exists_iteratedLinearSet`: the resulting linear set of rank $2^m$ in
$\mathrm{PG}(1, E)$ can be realized as `LinearMap.graph g` for an $F$-linear endomorphism
$g : E \to_F E$, avoiding both $\langle(0, 1)\rangle_E$ and $\langle(1, 0)\rangle_E$. -/
theorem exists_iteratedLinearSet_graph {F : Type u} {K₀ : Type v} [Field F] [Finite F]
    [Field K₀] [Finite K₀] [Algebra F K₀] (hK₀ : Module.finrank F K₀ = 2)
    {U₀ : Submodule F (K₀ × K₀)} (hU₀ : Module.finrank F U₀ = 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E) (g : E →ₗ[F] E),
      Module.finrank F E = 2 ^ m ∧
      Module.finrank F (LinearMap.graph g) = 2 ^ m ∧
      ptInfty E ∉ linearSet E (LinearMap.graph g) ∧
      ptZero E ∉ linearSet E (LinearMap.graph g) ∧
      linearSetWeightEnum E (LinearMap.graph g) =
        (∑ k ∈ Finset.Ico 1 m,
          2 * Polynomial.C (∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1)) *
            Polynomial.X ^ 2 ^ k) +
          Polynomial.C (∏ i ∈ Finset.Ico 1 m, (Nat.card F ^ 2 ^ i - 1)) *
            linearSetWeightEnum K₀ U₀ ∧
      (linearSet E (LinearMap.graph g)).ncard =
        (linearSet K₀ U₀).ncard * (∏ i ∈ Finset.Ico 1 m, (Nat.card F ^ 2 ^ i - 1)) +
          2 * ∑ k ∈ Finset.Ico 1 m, ∏ i ∈ Finset.Ico (k + 1) m, (Nat.card F ^ 2 ^ i - 1) := by
  obtain ⟨E, instF, instFin, instA, U, hFE, hU, hWE, hcard⟩ := exists_iteratedLinearSet hK₀ hU₀ hm
  obtain ⟨g, hG, hinf, h0, hWE_g, hcard_g⟩ :=
    exists_graph_eq_weightEnum U (hU.trans hFE.symm)
  exact ⟨E, instF, instFin, instA, g, hFE, hG.trans hFE, hinf, h0,
    hWE_g.trans hWE, hcard_g.trans hcard⟩

end IteratedTower

/-! ### 4. Linear Sets with Many Weights Over $\mathbb{F}_2$ -/

section ManyWeightsZModTwo

/-- Over $\mathbb{F}_2$, for every $m \ge 1$ there exists a finite extension $E / \mathbb{F}_2$ of
degree $2^m$ and an $\mathbb{F}_2$-linear map $g : E \to_{\mathbb{F}_2} E$ whose linear set
$L_g \subseteq \mathrm{PG}(1, 2^{2^m})$ has rank $2^m$, avoids $\langle(0, 1)\rangle_E$, realizes
exact point counts $3 \prod_{i=1}^{m-1} (2^{2^i} - 1)$ of weight $1$ and
$2 \prod_{i=k+1}^{m-1} (2^{2^i} - 1)$ of weight $2^k$ ($1 \le k \le m - 1$), no points of any other
weight, and total size
$\prod_{i=0}^{m-1} (2^{2^i} - 1) + 2 \sum_{k=0}^{m-1} \prod_{i=k+1}^{m-1} (2^{2^i} - 1)$. -/
theorem exists_manyWeights_zmod_two {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (ZMod 2) E) (g : E →ₗ[ZMod 2] E),
      Module.finrank (ZMod 2) E = 2 ^ m ∧
      Module.finrank (ZMod 2) (LinearMap.graph g) = 2 ^ m ∧
      ptInfty E ∉ linearSet E (LinearMap.graph g) ∧
      {P ∈ linearSet E (LinearMap.graph g) |
        linearSetWeight E (LinearMap.graph g) P = 1}.ncard =
        3 * ∏ i ∈ Finset.Ico 1 m, (2 ^ 2 ^ i - 1) ∧
      (∀ k ∈ Finset.Ico 1 m,
        {P ∈ linearSet E (LinearMap.graph g) |
          linearSetWeight E (LinearMap.graph g) P = 2 ^ k}.ncard =
          2 * ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1)) ∧
      (∀ w : ℕ, w ≠ 1 → (∀ k ∈ Finset.Ico 1 m, w ≠ 2 ^ k) →
        {P ∈ linearSet E (LinearMap.graph g) |
          linearSetWeight E (LinearMap.graph g) P = w}.ncard = 0) ∧
      (linearSet E (LinearMap.graph g)).ncard =
        (∏ i ∈ Finset.Ico 0 m, (2 ^ 2 ^ i - 1)) +
          2 * ∑ k ∈ Finset.Ico 0 m, ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) := by
  let K₀ := GaloisField 2 2
  have hK₀ : Module.finrank (ZMod 2) K₀ = 2 := GaloisField.finrank 2 two_ne_zero
  let f₀ := FiniteField.frobeniusLinearMap (ZMod 2) K₀
  let U₀ := LinearMap.graph f₀
  have hU₀ : Module.finrank (ZMod 2) U₀ = 2 := (finrank_linearMap_graph f₀).trans hK₀
  obtain ⟨_, _, _, hU₀_card, hWf₀⟩ := frobeniusLinearMap_quadratic_weightEnum hK₀
  obtain ⟨E, instF, instFin, instA, g, hFE, hG, hinf, _, hWE, hcard⟩ :=
    exists_iteratedLinearSet_graph hK₀ hU₀ hm
  have hcard2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  rw [hWf₀, hcard2] at hWE
  rw [hU₀_card, hcard2] at hcard
  have _ : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  have _ : Module.Finite (ZMod 2) (LinearMap.graph g) := Module.Finite.of_finite
  have hcoeff : ∀ w : ℕ, (linearSetWeightEnum E (LinearMap.graph g)).coeff w =
      (∑ k ∈ Finset.Ico 1 m,
        if w = 2 ^ k then 2 * ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) else 0) +
      (if w = 1 then 3 * ∏ i ∈ Finset.Ico 1 m, (2 ^ 2 ^ i - 1) else 0) := by
    intro w
    rw [hWE, coeff_add, finsetSum_coeff]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_ofNat (Polynomial.C : ℕ →+* ℕ[X]) 2, ← map_mul, coeff_C_mul_X_pow]
    · rw [← mul_assoc, ← map_mul, coeff_C_mul_X]
      simp [mul_comm]
  have hw1 : {P ∈ linearSet E (LinearMap.graph g) |
      linearSetWeight E (LinearMap.graph g) P = 1}.ncard =
      3 * ∏ i ∈ Finset.Ico 1 m, (2 ^ 2 ^ i - 1) := by
    have hc := hcoeff 1
    rw [coeff_linearSetWeightEnum] at hc
    have hsum0 : ∑ k ∈ Finset.Ico 1 m,
        (if (1 : ℕ) = 2 ^ k then 2 * ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hne : (1 : ℕ) ≠ 2 ^ k := by
        have : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
        omega
      simp [hne]
    simpa [hsum0] using hc
  have hwk : ∀ k ∈ Finset.Ico 1 m,
      {P ∈ linearSet E (LinearMap.graph g) |
        linearSetWeight E (LinearMap.graph g) P = 2 ^ k}.ncard =
        2 * ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow_ne1 : 2 ^ k ≠ 1 := by
      have : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
      omega
    have hpow_nz : 2 ^ k ≠ 0 := pow_ne_zero k (by omega)
    have hc := hcoeff (2 ^ k)
    rw [coeff_linearSetWeightEnum, ite_eq_right hpow_nz] at hc
    rw [hc, ite_eq_right hpow_ne1, add_zero, Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hpow_ne : 2 ^ k ≠ 2 ^ k' := fun h ↦ hk' (Nat.pow_right_injective (by omega) h).symm
      simp [hpow_ne]
    · intro hnot
      exact (hnot hk).elim
  have hwother : ∀ w : ℕ, w ≠ 1 → (∀ k ∈ Finset.Ico 1 m, w ≠ 2 ^ k) →
      {P ∈ linearSet E (LinearMap.graph g) |
        linearSetWeight E (LinearMap.graph g) P = w}.ncard = 0 := by
    intro w hw1' hwk'
    by_cases hw0 : w = 0
    · subst hw0
      have hfin_set : {P ∈ linearSet E (LinearMap.graph g) |
          linearSetWeight E (LinearMap.graph g) P = 0}.Finite :=
        (Set.toFinite _).subset fun _ h ↦ h.1
      rw [Set.ncard_eq_zero hfin_set, Set.eq_empty_iff_forall_notMem]
      rintro P ⟨hP, hPw⟩
      have hpos := (linearSetWeight_pos_iff_mem_linearSet (LinearMap.graph g) P).mpr hP
      omega
    · have hc := hcoeff w
      rw [coeff_linearSetWeightEnum, ite_eq_right hw0] at hc
      have hsum0 : ∑ k ∈ Finset.Ico 1 m,
          (if w = 2 ^ k then 2 * ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [hwk' k hk]
      simpa [hsum0, hw1'] using hc
  have hcard' : (linearSet E (LinearMap.graph g)).ncard =
      (∏ i ∈ Finset.Ico 0 m, (2 ^ 2 ^ i - 1)) +
        2 * ∑ k ∈ Finset.Ico 0 m, ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) := by
    have herase : (Finset.Ico 0 m).erase 0 = Finset.Ico 1 m := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_Ico]
      omega
    have hP_split : ∏ i ∈ Finset.Ico 0 m, (2 ^ 2 ^ i - 1) =
        ∏ i ∈ Finset.Ico 1 m, (2 ^ 2 ^ i - 1) := by
      rw [← Finset.mul_prod_erase (Finset.Ico 0 m) (fun i ↦ 2 ^ 2 ^ i - 1)
        (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩), herase]
      norm_num
    have hS_split : ∑ k ∈ Finset.Ico 0 m, ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) =
        (∏ i ∈ Finset.Ico 1 m, (2 ^ 2 ^ i - 1)) +
          ∑ k ∈ Finset.Ico 1 m, ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) := by
      rw [← Finset.add_sum_erase (Finset.Ico 0 m)
        (fun k ↦ ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1))
        (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩), herase, zero_add]
    rw [hcard, hP_split, hS_split]
    ring
  exact ⟨E, inferInstance, inferInstance, inferInstance, g, hFE, hG, hinf, hw1, hwk, hwother,
    hcard'⟩

end ManyWeightsZModTwo

end Papers.arxiv_2511_20057
