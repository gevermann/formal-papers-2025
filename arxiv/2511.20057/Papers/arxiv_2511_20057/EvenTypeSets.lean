module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geertrui Van de Voorde, Ferdinando Zullo, "On the weight distribution of linear sets with
complementary weights and related constructions", arXiv:2511.20057 (v1),
https://arxiv.org/abs/2511.20057v1. Original paper copyright (c) 2025 Geertrui Van de Voorde,
Ferdinando Zullo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import Papers.arxiv_2511_20057.IterativeConstruction

import PaperLib.FieldTheory.Finite.NormalBasis
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Sets of Even Type Constructed from Binary Linear Sets

Formalization of Section 5.3 (*"On certain sets of even type"*) of `arxiv:2511.20057` (*"On the
weight distribution of linear sets with complementary weights and related constructions"* by
Geertrui Van de Voorde and Ferdinando Zullo, `arXiv:2511.20057v1`) under standard Lean axioms:

1. **Sets of even type (`Papers.arxiv_2511_20057.IsEvenTypeSet`)**: a point set in an incidence
   geometry whose intersection with every line has even cardinality.
2. **Translation sets in $\mathrm{PG}(2, q)$ (`Papers.arxiv_2511_20057.lineXZero`,
   `Papers.arxiv_2511_20057.translationAffineSet`,
   `Papers.arxiv_2511_20057.translationInfinitySet`,
   `Papers.arxiv_2511_20057.translationEvenSet`,
   `Papers.arxiv_2511_20057.translationEvenSet_isEvenType_and_sizes`)**: for any
   $\mathbb{F}_2$-linear map $g : K \to_{\mathbb{F}_2} K$ over $K = \mathbb{F}_{2^s}$,
   $\overline{\mathcal{S}} = \mathcal{S} \cup \mathcal{S}_\infty$ (repaired to run over all
   $x \in K$, since omitting $x = 0$ leaves $|\mathcal{S}| = q - 1$ rather than $q$) is a set of
   even type of size $2q + 1 - |L_g|$ whose line intersection numbers are
   $\{0, q + 1 - |L_g|\} \cup (\{2\} \text{ if } L_g \ne \mathrm{PG}(1, q)) \cup
   \{2^{w_{L_g}(P)} \mid P \in L_g\}$.
3. **Erratum counterexample (`Papers.arxiv_2511_20057.lem_translationset_kstar_counterexample`)**:
   concrete counterexample over $K = \mathbb{F}_4$ with $g = 0$ showing that restricting
   $\mathcal{S}$ to $x \in K^\times$ produces a $7$-point set that fails even-type and has
   cardinality $\ne 2q + 1 - |L_g| = 8$.
4. **Even sets with few weights (`Papers.arxiv_2511_20057.exists_evenTypeSet_fewWeights`)**: for
   every $r \ge 1$ and $q = 2^{2r}$, an even-type set in $\mathrm{PG}(2, q)$ of size
   $q + 2\sqrt{q} - 2$ with line intersection numbers $\{0, 2, \sqrt{q}, 2(\sqrt{q} - 1)\}$.
5. **Even sets with many weights (`Papers.arxiv_2511_20057.exists_evenTypeSet_manyWeights`)**:
   for every $m \ge 1$ and $q = 2^{2^m}$, an even-type set in $\mathrm{PG}(2, q)$ of size
   $2q + 1 - |L_g|$ realizing all line intersection numbers $0, 2, 2^2, 2^{2^2}, \dots,
   2^{2^{m-1}}$ and $q + 1 - |L_g|$.
6. **Joint non-vacuity witnesses (`Papers.arxiv_2511_20057.translationset_nonvacuity`,
   `Papers.arxiv_2511_20057.evensetfewweights_r_two_witness`,
   `Papers.arxiv_2511_20057.evenset_m_two_witness`)**: explicit finite-field instantiations.

## Main declarations

* `Papers.arxiv_2511_20057.IsEvenTypeSet`
* `Papers.arxiv_2511_20057.lineXZero`
* `Papers.arxiv_2511_20057.translationAffineSet`
* `Papers.arxiv_2511_20057.translationInfinitySet`
* `Papers.arxiv_2511_20057.translationEvenSet`
* `Papers.arxiv_2511_20057.translationEvenSet_isEvenType_and_sizes`
* `Papers.arxiv_2511_20057.lem_translationset_kstar_counterexample`
* `Papers.arxiv_2511_20057.exists_evenTypeSet_fewWeights`
* `Papers.arxiv_2511_20057.exists_evenTypeSet_manyWeights`
* `Papers.arxiv_2511_20057.translationset_nonvacuity`
* `Papers.arxiv_2511_20057.evensetfewweights_r_two_witness`
* `Papers.arxiv_2511_20057.evenset_m_two_witness`

## Source correspondence

* `main.tex` (Section 5.3):
  * Definition (lines 685): `Papers.arxiv_2511_20057.IsEvenTypeSet`.
  * `\label{lem:translationset}` (lines 690–696):
    `Papers.arxiv_2511_20057.lineXZero`, `Papers.arxiv_2511_20057.translationAffineSet`,
    `Papers.arxiv_2511_20057.translationInfinitySet`,
    `Papers.arxiv_2511_20057.translationEvenSet`,
    `Papers.arxiv_2511_20057.translationEvenSet_isEvenType_and_sizes`,
    `Papers.arxiv_2511_20057.lem_translationset_kstar_counterexample`.
  * `\label{cor:evensetfewweights}` (lines 700–705):
    `Papers.arxiv_2511_20057.exists_evenTypeSet_fewWeights`.
  * `\label{cor:evenset}` (lines 710–717):
    `Papers.arxiv_2511_20057.exists_evenTypeSet_manyWeights`.

## Formalization Notes

* `\label{lem:translationset}` (`main.tex` line 691, `arXiv:2511.20057v1`): states
  $\mathcal{S} = \{\langle(1, x, g(x))\rangle \mid x \in \mathbb{F}_q^*\}$ while the proof at
  line 694 uses $|\mathcal{S}| = q$, which requires $x \in \mathbb{F}_q$; formalized with `x : K`
  and witnessed by `Papers.arxiv_2511_20057.lem_translationset_kstar_counterexample`.
* `\label{cor:evensetfewweights}` (`main.tex` line 701 and proof line 704, `arXiv:2511.20057v1`):
  the proof writes "weight $\sqrt{q}$" for the two heavy points, whereas their weight over
  $\mathbb{F}_2$ is $r = \log_2 \sqrt{q}$ ($q = 2^{2r}$), yielding line intersection size
  $2^r = \sqrt{q}$ and set size $q + 2\sqrt{q} - 2$ for all $r \ge 1$ (proved faithfully in
  `Papers.arxiv_2511_20057.exists_evenTypeSet_fewWeights`).
-/

public section

namespace Papers.arxiv_2511_20057

open scoped LinearAlgebra.Projectivization
open Polynomial Projectivization

/-! ### 1. Sets of Even Type and Translation Sets -/

section EvenTypeDefs

/-- A point set $B$ in an incidence structure $(P, L)$ is a *set of even type* if every line
$l : L$ meets $B$ in an even number of points. -/
def IsEvenTypeSet (P L : Type*) [Membership P L] (B : Set P) : Prop :=
  ∀ l : L, Even {p : P | p ∈ B ∧ p ∈ l}.ncard

/-- Definitional unfolding of `Papers.arxiv_2511_20057.IsEvenTypeSet`. -/
theorem isEvenTypeSet_def (P L : Type*) [Membership P L] (B : Set P) :
    IsEvenTypeSet P L B = ∀ l : L, Even {p : P | p ∈ B ∧ p ∈ l}.ncard := by
  rfl

/-- Characterization of `Papers.arxiv_2511_20057.IsEvenTypeSet`. -/
@[simp, grind =]
theorem isEvenTypeSet_iff {P L : Type*} [Membership P L] {B : Set P} :
    IsEvenTypeSet P L B ↔ ∀ l : L, Even {p : P | p ∈ B ∧ p ∈ l}.ncard := by
  rfl

/-- The line $X = 0$ in the projective plane `ℙ K (Fin 3 → K)`, represented by dual coordinates
`![1, 0, 0]`. -/
def lineXZero (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  mk K ![1, 0, 0] (by simp)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.lineXZero`. -/
theorem lineXZero_def (K : Type*) [Field K] :
    lineXZero K = mk K ![1, 0, 0] (by simp) := by
  rfl

section TranslationCarriers

section Helpers

variable {K : Type*} [Field K]

private lemma vec_one_ne_zero (x y : K) : (![1, x, y] : Fin 3 → K) ≠ 0 := fun h ↦
  one_ne_zero (congr_fun h 0)

private lemma pt_inj_one {x₁ x₂ y₁ y₂ : K} :
    mk K ![1, x₁, y₁] (vec_one_ne_zero x₁ y₁) = mk K ![1, x₂, y₂] (vec_one_ne_zero x₂ y₂) ↔
      x₁ = x₂ ∧ y₁ = y₂ := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c = 1 := by simpa using congr_fun hc 0
    subst hc0
    exact ⟨by simpa using (congr_fun hc 1).symm, by simpa using (congr_fun hc 2).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by simp⟩

end Helpers

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The affine translation set
$\mathcal{S} = \{\langle(1, x, g(x))\rangle_K \mid x \in K\} \subseteq \mathbb{P}_K(K^3)$
associated with an $\mathbb{F}_2$-linear map $g : K \to_{\mathbb{F}_2} K$. -/
def translationAffineSet (g : K →ₗ[ZMod 2] K) : Set (ℙ K (Fin 3 → K)) :=
  {P | ∃ x : K, mk K ![1, x, g x] (by intro h; exact one_ne_zero (congr_fun h 0)) = P}

/-- Definitional unfolding of `Papers.arxiv_2511_20057.translationAffineSet`. -/
theorem translationAffineSet_def (g : K →ₗ[ZMod 2] K) :
    translationAffineSet g =
      {P | ∃ x : K, mk K ![1, x, g x] (by intro h; exact one_ne_zero (congr_fun h 0)) = P} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2511_20057.translationAffineSet`. -/
@[simp, grind =]
theorem mem_translationAffineSet_iff {g : K →ₗ[ZMod 2] K} {P : ℙ K (Fin 3 → K)} :
    P ∈ translationAffineSet g ↔
      ∃ x : K, mk K ![1, x, g x] (by intro h; exact one_ne_zero (congr_fun h 0)) = P := by
  rfl

/-- Cardinality of `translationAffineSet g`: $|\mathcal{S}| = |K|$. -/
theorem ncard_translationAffineSet (g : K →ₗ[ZMod 2] K) :
    (translationAffineSet g).ncard = Nat.card K := by
  let φ : K → ℙ K (Fin 3 → K) := fun x ↦ mk K ![1, x, g x] (vec_one_ne_zero x (g x))
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ (pt_inj_one.mp h).1
  have hset : translationAffineSet g = φ '' Set.univ := by
    ext P
    simp [mem_translationAffineSet_iff, φ]
  rw [hset, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ]

/-- The infinity component
$\mathcal{S}_\infty = \{\langle(0, a, b)\rangle_K \in (X = 0) \mid
\langle(a, b)\rangle_K \notin L_g\}$
of the translation set associated with $g : K \to_{\mathbb{F}_2} K$. -/
noncomputable def translationInfinitySet (g : K →ₗ[ZMod 2] K) : Set (ℙ K (Fin 3 → K)) :=
  {P | orthogonal P (lineXZero K) ∧
    ¬ ∃ x : K, ∃ hx : x ≠ 0,
      mk K ![0, x, g x] (by intro h; exact hx (congr_fun h 1)) = P}

/-- Definitional unfolding of `Papers.arxiv_2511_20057.translationInfinitySet`. -/
theorem translationInfinitySet_def (g : K →ₗ[ZMod 2] K) :
    translationInfinitySet g =
      {P | orthogonal P (lineXZero K) ∧
        ¬ ∃ x : K, ∃ hx : x ≠ 0,
          mk K ![0, x, g x] (by intro h; exact hx (congr_fun h 1)) = P} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2511_20057.translationInfinitySet`. -/
@[simp, grind =]
theorem mem_translationInfinitySet_iff {g : K →ₗ[ZMod 2] K} {P : ℙ K (Fin 3 → K)} :
    P ∈ translationInfinitySet g ↔
      orthogonal P (lineXZero K) ∧
        ¬ ∃ x : K, ∃ hx : x ≠ 0,
          mk K ![0, x, g x] (by intro h; exact hx (congr_fun h 1)) = P := by
  rfl

/-- The full translation set $\overline{\mathcal{S}} = \mathcal{S} \cup \mathcal{S}_\infty$ in
$\mathbb{P}_K(K^3)$ associated with $g : K \to_{\mathbb{F}_2} K$. -/
noncomputable def translationEvenSet (g : K →ₗ[ZMod 2] K) : Set (ℙ K (Fin 3 → K)) :=
  translationAffineSet g ∪ translationInfinitySet g

/-- Definitional unfolding of `Papers.arxiv_2511_20057.translationEvenSet`. -/
theorem translationEvenSet_def (g : K →ₗ[ZMod 2] K) :
    translationEvenSet g = translationAffineSet g ∪ translationInfinitySet g := by
  rfl

/-- Membership characterization for `Papers.arxiv_2511_20057.translationEvenSet`. -/
@[simp, grind =]
theorem mem_translationEvenSet_iff {g : K →ₗ[ZMod 2] K} {P : ℙ K (Fin 3 → K)} :
    P ∈ translationEvenSet g ↔ P ∈ translationAffineSet g ∨ P ∈ translationInfinitySet g := by
  rfl

end TranslationCarriers

end EvenTypeDefs

/-! ### 2. Even-Type Property and Line Intersection Spectrum (`lem:translationset`) -/

section TranslationSetLemma

private lemma dot3 {K : Type*} [Field K] (u v : Fin 3 → K) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma orthogonal_lineXZero_mk_iff {K : Type*} [Field K]
    {v : Fin 3 → K} (hv : v ≠ 0) :
    orthogonal (mk K v hv) (lineXZero K) ↔ v 0 = 0 := by
  rw [lineXZero_def, orthogonal_mk, dot3]
  simp

private lemma orthogonal_mk_iff {K : Type*} [Field K] {p w : Fin 3 → K}
    (hp : p ≠ 0) (hw : w ≠ 0) :
    orthogonal (mk K p hp) (mk K w hw) ↔ p 0 * w 0 + p 1 * w 1 + p 2 * w 2 = 0 := by
  rw [orthogonal_mk, dot3]

private lemma exists_mk_lineXZero {K : Type*} [Field K] {P : ℙ K (Fin 3 → K)}
    (hP : orthogonal P (lineXZero K)) :
    ∃ (y z : K) (hyz : (y, z) ≠ (0, 0)),
      mk K ![0, y, z] (fun h ↦ hyz (Prod.ext (congr_fun h 1) (congr_fun h 2))) = P := by
  induction P using Projectivization.ind with | h v hv =>
  have hv0 : v 0 = 0 := (orthogonal_lineXZero_mk_iff hv).mp hP
  have hyz : (v 1, v 2) ≠ (0, 0) := fun h ↦ hv <| by
    ext i; fin_cases i
    · exact hv0
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  refine ⟨v 1, v 2, hyz, ?_⟩
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  ext i; fin_cases i <;> simp [hv0]

private lemma mk_zero_eq_iff_pair {K : Type*} [Field K] {y₁ z₁ y₂ z₂ : K}
    (h₁ : (![0, y₁, z₁] : Fin 3 → K) ≠ 0) (h₂ : (![0, y₂, z₂] : Fin 3 → K) ≠ 0)
    (hyz₁ : (y₁, z₁) ≠ (0, 0)) (hyz₂ : (y₂, z₂) ≠ (0, 0)) :
    mk K ![0, y₁, z₁] h₁ = mk K ![0, y₂, z₂] h₂ ↔
      mk K (y₁, z₁) hyz₁ = mk K (y₂, z₂) hyz₂ := by
  rw [mk_eq_mk_iff', mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, Prod.ext (by simpa using congr_fun hc 1) (by simpa using congr_fun hc 2)⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext i; fin_cases i
    · simp
    · simpa using congrArg Prod.fst hc
    · simpa using congrArg Prod.snd hc

private lemma pow_two_add_eq_zero_add {K : Type*} [Field K] [Algebra (ZMod 2) K] (x : K) :
    x + x = 0 := by
  have h := map_add (algebraMap (ZMod 2) K) (1 : ZMod 2) 1
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, map_zero, map_one] at h
  calc x + x = (1 + 1) * x := by ring
    _ = 0 * x := by rw [← h]
    _ = 0 := zero_mul x

private lemma sub_eq_add_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K] (x y : K) :
    x - y = x + y := by
  have hy : -y = y := neg_eq_iff_add_eq_zero.mpr (pow_two_add_eq_zero_add y)
  rw [sub_eq_add_neg, hy]

private lemma mk_pair_eq_swap_of_add_mul_zero {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {y z w₁ w₂ : K} (hyz : (y, z) ≠ (0, 0)) (hw12 : (w₁, w₂) ≠ (0, 0))
    (hdot : y * w₁ + z * w₂ = 0) :
    mk K (y, z) hyz =
      mk K (w₂, w₁) (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))) := by
  rw [mk_eq_mk_iff']
  by_cases hw1 : w₁ = 0
  · have hw2 : w₂ ≠ 0 := fun h2 ↦ hw12 (Prod.ext hw1 h2)
    have hz0 : z = 0 :=
      (mul_eq_zero.mp (by rwa [hw1, mul_zero, zero_add] at hdot)).resolve_right hw2
    refine ⟨y * w₂⁻¹, Prod.ext ?_ ?_⟩
    · dsimp only [Prod.smul_mk, smul_eq_mul]; rw [mul_assoc, inv_mul_cancel₀ hw2, mul_one]
    · dsimp only [Prod.smul_mk, smul_eq_mul]; rw [hw1, mul_zero, hz0]
  · have hmul : y * w₁ = z * w₂ := sub_eq_zero.mp ((sub_eq_add_zmod2 (y * w₁) (z * w₂)).trans hdot)
    refine ⟨z * w₁⁻¹, Prod.ext ?_ ?_⟩
    · dsimp only [Prod.smul_mk, smul_eq_mul]
      calc z * w₁⁻¹ * w₂ = z * w₂ * w₁⁻¹ := by ring
        _ = y * w₁ * w₁⁻¹ := by rw [← hmul]
        _ = y := by simp [hw1]
    · dsimp only [Prod.smul_mk, smul_eq_mul]; rw [mul_assoc, inv_mul_cancel₀ hw1, mul_one]

private lemma linearSet_graph_eq_image {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (g : K →ₗ[ZMod 2] K) :
    linearSet K (LinearMap.graph g) =
      {Q | ∃ x : K, ∃ hx : x ≠ 0, mk K (x, g x) (fun h ↦ hx (congrArg Prod.fst h)) = Q} := by
  ext Q
  rw [mem_linearSet_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, hxy0, rfl⟩
    have hy : y = g x := (LinearMap.mem_graph_iff g (x, y)).mp hmem
    subst hy
    have hx : x ≠ 0 := fun h ↦ by
      subst h; rw [map_zero] at hxy0; exact hxy0 rfl
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, g x), (LinearMap.mem_graph_iff g (x, g x)).mpr rfl,
      fun h ↦ hx (congrArg Prod.fst h), rfl⟩

/-- **Translation set theorem (`lem:translationset`, repaired `x : K`)**: over a finite field
$K$ of characteristic $2$ ($q = |K| = 2^s$) and an $\mathbb{F}_2$-linear map
$g : K \to_{\mathbb{F}_2} K$, the translation set $\overline{\mathcal{S}} = \mathcal{S} \cup
\mathcal{S}_\infty$ in $\mathrm{PG}(2, q)$ is a set of even type of cardinality
$2q + 1 - |L_g|$, whose line intersection sizes are precisely
$\{0, q + 1 - |L_g|\} \cup (\{2\} \text{ if } L_g \ne \mathrm{PG}(1, q)) \cup
\{2^{w_{L_g}(P)} \mid P \in L_g\}$. -/
theorem translationEvenSet_isEvenType_and_sizes {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (g : K →ₗ[ZMod 2] K) :
    let _ := Configuration.ofField.projectivePlane K
    let U := LinearMap.graph g
    IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) (translationEvenSet g) ∧
      (translationEvenSet g).ncard = 2 * Nat.card K + 1 - (linearSet K U).ncard ∧
      {n : ℕ | ∃ l : ℙ K (Fin 3 → K),
          {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ l}.ncard = n} =
        {0, Nat.card K + 1 - (linearSet K U).ncard} ∪
          (if linearSet K U = Set.univ then ∅ else {2}) ∪
          {n : ℕ | ∃ P ∈ linearSet K U, n = 2 ^ linearSetWeight K U P} := by
  classical
  let _ := Configuration.ofField.projectivePlane K
  let U : Submodule (ZMod 2) (K × K) := LinearMap.graph g
  have hK_fin2 : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  have hU_fin : Module.Finite (ZMod 2) U := Module.Finite.of_finite
  let embL : ℙ K (K × K) → ℙ K (Fin 3 → K) :=
    Projectivization.lift
      (fun v : {p : K × K // p ≠ 0} ↦
        mk K ![0, v.1.1, v.1.2] (fun h ↦ v.2 (Prod.ext (congr_fun h 1) (congr_fun h 2))))
      (fun ⟨a, ha⟩ ⟨b, hb⟩ t h ↦ by
        rw [mk_eq_mk_iff']
        refine ⟨t, ?_⟩
        ext i; fin_cases i
        · simp
        · simpa using (congrArg Prod.fst h).symm
        · simpa using (congrArg Prod.snd h).symm)
  have hembL_mk : ∀ (p : K × K) (hp : p ≠ 0),
      embL (mk K p hp) =
        mk K ![0, p.1, p.2] (fun h ↦ hp (Prod.ext (congr_fun h 1) (congr_fun h 2))) :=
    fun _ _ ↦ rfl
  have hembL_inj : Function.Injective embL := by
    intro P₁ P₂ h
    induction P₁ using Projectivization.ind with | h v₁ hv₁ =>
    induction P₂ using Projectivization.ind with | h v₂ hv₂ =>
    rw [hembL_mk, hembL_mk] at h
    exact (mk_zero_eq_iff_pair _ _ hv₁ hv₂).mp h
  have hembL_mem : ∀ P : ℙ K (K × K), orthogonal (embL P) (lineXZero K) := by
    intro P
    induction P using Projectivization.ind with | h v hv =>
    rw [hembL_mk, orthogonal_lineXZero_mk_iff]; rfl
  have hembL_bij : Set.BijOn embL Set.univ {P : ℙ K (Fin 3 → K) | orthogonal P (lineXZero K)} := by
    refine ⟨fun P _ ↦ hembL_mem P, fun P₁ _ P₂ _ h ↦ hembL_inj h, fun P hP ↦ ?_⟩
    obtain ⟨y, z, hyz, rfl⟩ := exists_mk_lineXZero hP
    exact ⟨mk K (y, z) hyz, trivial, rfl⟩
  have hSinf_eq : translationInfinitySet g = embL '' (linearSet K U)ᶜ := by
    ext P
    rw [mem_translationInfinitySet_iff, Set.mem_image]
    constructor
    · rintro ⟨hPX, hnot⟩
      obtain ⟨Q, _, rfl⟩ := hembL_bij.surjOn hPX
      refine ⟨Q, fun hQL ↦ ?_, rfl⟩
      rw [linearSet_graph_eq_image] at hQL
      obtain ⟨x, hx, rfl⟩ := hQL
      exact hnot ⟨x, hx, rfl⟩
    · rintro ⟨Q, hQnot, rfl⟩
      refine ⟨hembL_mem Q, fun ⟨x, hx, hEq⟩ ↦ hQnot ?_⟩
      rw [linearSet_graph_eq_image]
      have hmk : embL Q = embL (mk K (x, g x) (fun h ↦ hx (congrArg Prod.fst h))) := by
        simpa [hembL_mk] using hEq.symm
      exact ⟨x, hx, (hembL_inj hmk).symm⟩
  have hdisj : Disjoint (translationAffineSet g) (translationInfinitySet g) := by
    rw [Set.disjoint_left]
    rintro P ⟨x, rfl⟩ hP
    have hPX := (mem_translationInfinitySet_iff.mp hP).1
    rw [orthogonal_lineXZero_mk_iff] at hPX
    exact one_ne_zero hPX
  have hcard_proj : (Set.univ : Set (ℙ K (K × K))).ncard = Nat.card K + 1 := by
    rw [ncard_univ_eq_qSum, Module.finrank_prod, Module.finrank_self,
      qSum_succ, qSum_one, pow_one, add_comm]
  have hL_le : (linearSet K U).ncard ≤ Nat.card K + 1 := by
    have h1 : (linearSet K U).ncard ≤ (Set.univ : Set (ℙ K (K × K))).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [hcard_proj] at h1
  have hSinf_card : (translationInfinitySet g).ncard = Nat.card K + 1 - (linearSet K U).ncard := by
    rw [hSinf_eq, Set.ncard_image_of_injective _ hembL_inj,
      Set.ncard_compl (linearSet K U), ← Set.ncard_univ (α := ℙ K (K × K)), hcard_proj]
  have hfull_card : (translationEvenSet g).ncard =
      2 * Nat.card K + 1 - (linearSet K U).ncard := by
    rw [translationEvenSet_def,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_translationAffineSet, hSinf_card]
    omega
  have hinter_XZero : {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ lineXZero K} =
      translationInfinitySet g := by
    ext P
    simp only [Set.mem_ofPred_eq, mem_translationEvenSet_iff]
    constructor
    · rintro ⟨hS | hInf, hX⟩
      · obtain ⟨x, rfl⟩ := hS
        rw [Configuration.ofField.mem_iff, orthogonal_lineXZero_mk_iff] at hX
        exact False.elim (one_ne_zero hX)
      · exact hInf
    · intro hInf
      exact ⟨Or.inr hInf, (Configuration.ofField.mem_iff P (lineXZero K)).mpr
        (mem_translationInfinitySet_iff.mp hInf).1⟩
  have hcard_XZero :
      {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ lineXZero K}.ncard =
        Nat.card K + 1 - (linearSet K U).ncard := by
    rw [hinter_XZero, hSinf_card]
  have heven_XZero : Even (Nat.card K + 1 - (linearSet K U).ncard) := by
    have hK_even : Even (Nat.card K) := by
      have hcardK : Nat.card K = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K :=
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [hcardK, Nat.card_zmod]
      exact even_iff_two_dvd.mpr (dvd_pow_self 2 Module.finrank_pos.ne')
    have hL_odd : Odd (linearSet K U).ncard := by
      have _ : Fintype (linearSet K U) := Fintype.ofFinite _
      have hsum := sum_pow_linearSetWeight_sub_one (E := K) U
      have hsum_odd : Odd (∑ P ∈ (linearSet K U).toFinset,
          (Nat.card (ZMod 2) ^ linearSetWeight K U P - 1)) := by
        rw [hsum, Nat.card_zmod, finrank_linearMap_graph]
        have h2pow : Even (2 ^ Module.finrank (ZMod 2) K) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 Module.finrank_pos.ne')
        exact Nat.Even.sub_odd (Nat.one_le_pow _ 2 (by omega)) h2pow odd_one
      have hmod2 : ∀ P ∈ (linearSet K U).toFinset,
          (Nat.card (ZMod 2) ^ linearSetWeight K U P - 1) % 2 = 1 := fun P hP ↦ by
        rw [Nat.card_zmod]
        have hw_pos : 0 < linearSetWeight K U P :=
          (linearSetWeight_pos_iff_mem_linearSet U P).mpr ((Set.mem_toFinset).mp hP)
        have hev : Even (2 ^ linearSetWeight K U P) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 hw_pos.ne')
        exact Nat.odd_iff.mp (Nat.Even.sub_odd (Nat.one_le_pow _ 2 (by omega)) hev odd_one)
      have hcard_parity : (linearSet K U).ncard % 2 = 1 := by
        rw [Set.ncard_eq_toFinset_card' (linearSet K U)]
        have hsum_mod : (∑ P ∈ (linearSet K U).toFinset,
            (Nat.card (ZMod 2) ^ linearSetWeight K U P - 1)) % 2 =
            (linearSet K U).toFinset.card % 2 := by
          rw [Finset.sum_nat_mod]
          simp only [Finset.sum_congr rfl hmod2, Finset.sum_const, smul_eq_mul, mul_one]
        rw [← hsum_mod]
        exact Nat.odd_iff.mp hsum_odd
      exact Nat.odd_iff.mpr hcard_parity
    exact Nat.Odd.sub_odd (hK_even.add_odd odd_one) hL_odd
  have hline_other_dir : ∀ (w : Fin 3 → K) (hw : w ≠ 0),
      mk K w hw ≠ lineXZero K → (w 1, w 2) ≠ (0, 0) := fun w hw hne hpair ↦ hne <| by
    rw [lineXZero_def, mk_eq_mk_iff']
    have hw1 : w 1 = 0 := congrArg Prod.fst hpair
    have hw2 : w 2 = 0 := congrArg Prod.snd hpair
    refine ⟨w 0, ?_⟩
    ext i; fin_cases i
    · simp
    · simp [hw1]
    · simp [hw2]
  have hline_inf_inter : ∀ (w : Fin 3 → K) (hw : w ≠ 0) (hw12 : (w 1, w 2) ≠ (0, 0)),
      {P : ℙ K (Fin 3 → K) | orthogonal P (lineXZero K) ∧ P ∈ mk K w hw} =
        {embL (mk K (w 2, w 1) (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h)
          (congrArg Prod.fst h))))} := by
    intro w hw hw12
    have hd_ne : (w 2, w 1) ≠ (0, 0) :=
      fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hPX, hPl⟩
      obtain ⟨y, z, hyz, rfl⟩ := exists_mk_lineXZero hPX
      rw [Configuration.ofField.mem_iff, orthogonal_mk_iff _ hw] at hPl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, zero_add] at hPl
      rw [← mk_pair_eq_swap_of_add_mul_zero hyz hw12 hPl]; rfl
    · rintro rfl
      refine ⟨hembL_mem _, ?_⟩
      rw [hembL_mk, Configuration.ofField.mem_iff, orthogonal_mk_iff _ hw]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, zero_add, mul_comm (w 2) (w 1)]
      exact pow_two_add_eq_zero_add _
  have hline_aff_size : ∀ (w : Fin 3 → K) (hw : w ≠ 0) (hw12 : (w 1, w 2) ≠ (0, 0)),
      let D : ℙ K (K × K) := mk K (w 2, w 1)
        (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      {p : ℙ K (Fin 3 → K) | p ∈ translationAffineSet g ∧ p ∈ mk K w hw}.ncard =
        if ∃ x₀ : K, w 0 + x₀ * w 1 + g x₀ * w 2 = 0 then
          2 ^ linearSetWeight K U D
        else 0 := by
    intro w hw hw12 D
    let A : Set (ℙ K (Fin 3 → K)) :=
      {p : ℙ K (Fin 3 → K) | p ∈ translationAffineSet g ∧ p ∈ mk K w hw}
    let Ssol : Set K := {x : K | w 0 + x * w 1 + g x * w 2 = 0}
    let φ : K → ℙ K (Fin 3 → K) := fun x ↦ mk K ![1, x, g x] (vec_one_ne_zero x (g x))
    have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ (pt_inj_one.mp h).1
    have hA_eq : A = φ '' Ssol := by
      ext P
      simp only [A, Ssol, Set.mem_ofPred_eq, mem_translationAffineSet_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨x, rfl⟩, hPl⟩
        rw [Configuration.ofField.mem_iff, orthogonal_mk_iff _ hw] at hPl
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_mul] at hPl
        exact ⟨x, hPl, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, rfl⟩, ?_⟩
        rw [Configuration.ofField.mem_iff, orthogonal_mk_iff _ hw]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_mul]
        exact hx
    rw [show {p : ℙ K (Fin 3 → K) | p ∈ translationAffineSet g ∧ p ∈ mk K w hw} = A from rfl,
      hA_eq, Set.ncard_image_of_injective _ hφ_inj]
    split_ifs with hex
    · obtain ⟨x₀, hx₀⟩ := hex
      let V0 : Submodule (ZMod 2) K :=
        { carrier := {y : K | y * w 1 + g y * w 2 = 0}
          zero_mem' := by simp [map_zero]
          add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
            simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢; rw [map_add]; linear_combination hy₁ + hy₂
          smul_mem' := fun c {y} hy ↦ by
            simp only [Set.mem_ofPred_eq] at hy ⊢
            rw [map_smul, Algebra.smul_def, Algebra.smul_def]
            linear_combination (algebraMap (ZMod 2) K c) * hy }
      have hSsol_eq : Ssol = (fun y : K ↦ x₀ + y) '' (V0 : Set K) := by
        ext x
        simp only [Ssol, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
        constructor
        · intro hx
          refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
          change (x - x₀) * w 1 + g (x - x₀) * w 2 = 0
          rw [map_sub]; linear_combination hx - hx₀
        · rintro ⟨y, hy, rfl⟩
          change y * w 1 + g y * w 2 = 0 at hy
          rw [map_add]; linear_combination hx₀ + hy
      have hadd_inj : Function.Injective (fun y : K ↦ x₀ + y) := fun _ _ h ↦ add_left_cancel h
      rw [hSsol_eq, Set.ncard_image_of_injective _ hadd_inj, ← Nat.card_coe_set_eq]
      have heq_dim : Module.finrank (ZMod 2) V0 = linearSetWeight K U D := by
        rw [linearSetWeight_mk]
        let eV : V0 ≃ₗ[ZMod 2] ↥(((K ∙ (w 2, w 1)).restrictScalars (ZMod 2)) ⊓ U) :=
          { toFun := fun y ↦ ⟨(y.1, g y.1), by
              refine ⟨?_, (LinearMap.mem_graph_iff g _).mpr rfl⟩
              change (y.1, g y.1) ∈ K ∙ (w 2, w 1)
              rw [Submodule.mem_span_singleton]
              have hy : y.1 * w 1 + g y.1 * w 2 = 0 := y.2
              by_cases hw1 : w 1 = 0
              · have hw2 : w 2 ≠ 0 := fun h2 ↦ hw12 (Prod.ext hw1 h2)
                have hgy : g y.1 = 0 :=
                  (mul_eq_zero.mp (by rwa [hw1, mul_zero, zero_add] at hy)).resolve_right hw2
                refine ⟨y.1 * (w 2)⁻¹, Prod.ext ?_ ?_⟩
                · dsimp only [Prod.smul_mk, smul_eq_mul]
                  rw [mul_assoc, inv_mul_cancel₀ hw2, mul_one]
                · dsimp only [Prod.smul_mk, smul_eq_mul]; rw [hw1, mul_zero, hgy]
              · have hmul : g y.1 * w 2 = y.1 * w 1 :=
                  (sub_eq_zero.mp ((sub_eq_add_zmod2 (y.1 * w 1) (g y.1 * w 2)).trans hy)).symm
                refine ⟨g y.1 * (w 1)⁻¹, Prod.ext ?_ ?_⟩
                · dsimp only [Prod.smul_mk, smul_eq_mul]
                  calc g y.1 * (w 1)⁻¹ * w 2 = (g y.1 * w 2) * (w 1)⁻¹ := by ring
                    _ = (y.1 * w 1) * (w 1)⁻¹ := by rw [hmul]
                    _ = y.1 := by simp [hw1]
                · dsimp only [Prod.smul_mk, smul_eq_mul]
                  rw [mul_assoc, inv_mul_cancel₀ hw1, mul_one]⟩
            invFun := fun p ↦ ⟨p.1.1, by
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.2.1
              have hc1 : c * w 2 = p.1.1 := congrArg Prod.fst hc
              have hc2 : c * w 1 = p.1.2 := congrArg Prod.snd hc
              have hgr : p.1.2 = g p.1.1 := (LinearMap.mem_graph_iff g p.1).mp p.2.2
              change p.1.1 * w 1 + g p.1.1 * w 2 = 0
              rw [← hgr, ← hc1, ← hc2]
              have hadd := pow_two_add_eq_zero_add (c * w 2 * w 1)
              linear_combination hadd⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (Prod.ext rfl (map_add g _ _))
            map_smul' := fun c y ↦ Subtype.ext (Prod.ext rfl (map_smul g _ _))
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, hp⟩ ↦
              Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff g _).mp hp.2).symm) }
        exact eV.finrank_eq
      change Nat.card ↥V0 = 2 ^ linearSetWeight K U D
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V0), Nat.card_zmod, heq_dim]
    · have hSsol_empty : Ssol = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hex ⟨x, hx⟩
      rw [hSsol_empty, Set.ncard_empty]
  have hline_other_size : ∀ (w : Fin 3 → K) (hw : w ≠ 0) (hw12 : (w 1, w 2) ≠ (0, 0)),
      let D : ℙ K (K × K) := mk K (w 2, w 1)
        (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ mk K w hw}.ncard =
        if D ∈ linearSet K U then
          if ∃ x₀ : K, w 0 + x₀ * w 1 + g x₀ * w 2 = 0 then
            2 ^ linearSetWeight K U D
          else 0
        else 2 := by
    intro w hw hw12 D
    have hdisj_l : Disjoint
        {p : ℙ K (Fin 3 → K) | p ∈ translationAffineSet g ∧ p ∈ mk K w hw}
        {p : ℙ K (Fin 3 → K) | p ∈ translationInfinitySet g ∧ p ∈ mk K w hw} :=
      Set.disjoint_left.mpr fun P h1 h2 ↦ Set.disjoint_left.mp hdisj h1.1 h2.1
    have hunion_l :
        {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ mk K w hw} =
          {p : ℙ K (Fin 3 → K) | p ∈ translationAffineSet g ∧ p ∈ mk K w hw} ∪
          {p : ℙ K (Fin 3 → K) | p ∈ translationInfinitySet g ∧ p ∈ mk K w hw} := by
      ext P; simp only [Set.mem_union, Set.mem_ofPred_eq, mem_translationEvenSet_iff]; tauto
    rw [hunion_l, Set.ncard_union_eq hdisj_l (Set.toFinite _) (Set.toFinite _),
      hline_aff_size w hw hw12]
    have hinf_line :
        {p : ℙ K (Fin 3 → K) | p ∈ translationInfinitySet g ∧ p ∈ mk K w hw} =
          if D ∈ linearSet K U then ∅ else {embL D} := by
      have hinter := hline_inf_inter w hw hw12
      ext P
      split_ifs with hDL
      · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hPinf, hPl⟩
        have hP_in : P ∈ {Q : ℙ K (Fin 3 → K) | orthogonal Q (lineXZero K) ∧ Q ∈ mk K w hw} :=
          ⟨(mem_translationInfinitySet_iff.mp hPinf).1, hPl⟩
        rw [hinter, Set.mem_singleton_iff] at hP_in
        subst hP_in
        rw [hSinf_eq, Set.mem_image] at hPinf
        obtain ⟨Q, hQnot, hQeq⟩ := hPinf
        exact hQnot (hembL_inj hQeq ▸ hDL)
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hPinf, hPl⟩
          have hP_in : P ∈ {Q : ℙ K (Fin 3 → K) | orthogonal Q (lineXZero K) ∧ Q ∈ mk K w hw} :=
            ⟨(mem_translationInfinitySet_iff.mp hPinf).1, hPl⟩
          rwa [hinter, Set.mem_singleton_iff] at hP_in
        · rintro rfl
          refine ⟨hSinf_eq ▸ ⟨D, hDL, rfl⟩, ?_⟩
          have hmem : embL D ∈ ({embL D} : Set (ℙ K (Fin 3 → K))) := rfl
          exact (hinter ▸ hmem).2
    have hsurj_sol : D ∉ linearSet K U → ∃ x₀ : K, w 0 + x₀ * w 1 + g x₀ * w 2 = 0 := by
      intro hDL'
      let Fmap : K →ₗ[ZMod 2] K :=
        { toFun := fun x ↦ x * w 1 + g x * w 2
          map_add' := fun x₁ x₂ ↦ by rw [map_add]; ring
          map_smul' := fun c x ↦ by
            rw [map_smul, Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
            ring }
      have hker : LinearMap.ker Fmap = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        rw [LinearMap.mem_ker] at hy
        change y * w 1 + g y * w 2 = 0 at hy
        by_contra hy0
        apply hDL'
        rw [linearSet_graph_eq_image]
        exact ⟨y, hy0, mk_pair_eq_swap_of_add_mul_zero (fun h ↦ hy0 (congrArg Prod.fst h)) hw12 hy⟩
      have hsurj := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
      obtain ⟨x₀, hx₀⟩ := hsurj (w 0)
      change x₀ * w 1 + g x₀ * w 2 = w 0 at hx₀
      refine ⟨x₀, ?_⟩
      calc w 0 + x₀ * w 1 + g x₀ * w 2 = w 0 + (x₀ * w 1 + g x₀ * w 2) := add_assoc _ _ _
        _ = w 0 + w 0 := by rw [hx₀]
        _ = 0 := pow_two_add_eq_zero_add _
    dsimp only [D]
    by_cases hDL : D ∈ linearSet K U
    · by_cases hex : ∃ x₀ : K, w 0 + x₀ * w 1 + g x₀ * w 2 = 0
      · rw [ite_eq_left hDL, ite_eq_left hex, hinf_line, ite_eq_left hDL, Set.ncard_empty,
          add_zero]
      · rw [ite_eq_left hDL, ite_eq_right hex, hinf_line, ite_eq_left hDL, Set.ncard_empty,
          add_zero]
    · have hex := hsurj_sol hDL
      rw [ite_eq_right hDL, ite_eq_left hex, hinf_line, ite_eq_right hDL, Set.ncard_singleton,
        (linearSetWeight_eq_zero_iff_notMem U D).mpr hDL, pow_zero]
  have heven : IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) (translationEvenSet g) := by
    intro l
    induction l using Projectivization.ind with | h w hw =>
    by_cases hX : mk K w hw = lineXZero K
    · rw [hX, hcard_XZero]; exact heven_XZero
    · have hw12 := hline_other_dir w hw hX
      rw [hline_other_size w hw hw12]
      split_ifs with hDL hex
      · have hw_pos : 0 < linearSetWeight K U
            (mk K (w 2, w 1)
              (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))) :=
          (linearSetWeight_pos_iff_mem_linearSet U _).mpr hDL
        exact even_iff_two_dvd.mpr (dvd_pow_self 2 hw_pos.ne')
      · exact Even.zero
      · exact even_two
  have hspec :
      {n : ℕ | ∃ l : ℙ K (Fin 3 → K),
          {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ l}.ncard = n} =
        {0, Nat.card K + 1 - (linearSet K U).ncard} ∪
          (if linearSet K U = Set.univ then ∅ else {2}) ∪
          {n : ℕ | ∃ P ∈ linearSet K U, n = 2 ^ linearSetWeight K U P} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, rfl⟩
      induction l using Projectivization.ind with | h w hw =>
      by_cases hX : mk K w hw = lineXZero K
      · left; left; right; rw [hX, hcard_XZero]
      · have hw12 := hline_other_dir w hw hX
        rw [hline_other_size w hw hw12]
        by_cases hDL : mk K (w 2, w 1)
            (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))) ∈ linearSet K U
        · rw [ite_eq_left hDL]
          by_cases hex : ∃ x₀ : K, w 0 + x₀ * w 1 + g x₀ * w 2 = 0
          · rw [ite_eq_left hex]; exact Or.inr ⟨_, hDL, rfl⟩
          · rw [ite_eq_right hex]; exact Or.inl (Or.inl (Or.inl rfl))
        · rw [ite_eq_right hDL]
          have hne : linearSet K U ≠ Set.univ := fun huniv ↦ hDL (huniv ▸ Set.mem_univ _)
          exact Or.inl (Or.inr (by rw [ite_eq_right hne]; rfl))
    · rintro (((rfl | rfl) | h2) | ⟨P, hPU, rfl⟩)
      · have hnonempty : ∃ P : ℙ K (K × K), P ∈ linearSet K U := by
          have hne : U ≠ ⊥ := by
            intro hbot
            have hdim : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) K :=
              finrank_linearMap_graph g
            have hpos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
            rw [hbot, finrank_bot] at hdim
            omega
          obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          exact ⟨mk K u hu0, mem_linearSet_iff.mpr ⟨u, hu, hu0, rfl⟩⟩
        obtain ⟨P₀, hP₀⟩ := hnonempty
        induction P₀ using Projectivization.ind with | h v hv =>
        let Fmap : K →ₗ[ZMod 2] K :=
          { toFun := fun z ↦ z * v.2 + g z * v.1
            map_add' := fun z₁ z₂ ↦ by rw [map_add]; ring
            map_smul' := fun c z ↦ by
              rw [map_smul]; simp only [Algebra.smul_def, RingHom.id_apply]; ring }
        have hker_ne : LinearMap.ker Fmap ≠ ⊥ := by
          intro hbot
          have hw_zero : linearSetWeight K U (mk K v hv) = 0 := by
            rw [linearSetWeight_mk]
            let eV : ↥(((K ∙ v).restrictScalars (ZMod 2)) ⊓ U) →ₗ[ZMod 2] LinearMap.ker Fmap :=
              { toFun := fun p ↦ ⟨p.1.1, by
                  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.2.1
                  have hc1 : c * v.1 = p.1.1 := congrArg Prod.fst hc
                  have hc2 : c * v.2 = p.1.2 := congrArg Prod.snd hc
                  have hgr : p.1.2 = g p.1.1 := (LinearMap.mem_graph_iff g p.1).mp p.2.2
                  rw [LinearMap.mem_ker]
                  change p.1.1 * v.2 + g p.1.1 * v.1 = 0
                  rw [← hgr, ← hc1, ← hc2]
                  have hadd := pow_two_add_eq_zero_add (c * v.1 * v.2)
                  linear_combination hadd⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            have heV_inj : Function.Injective eV := by
              intro p₁ p₂ h
              have hfst : p₁.1.1 = p₂.1.1 := congrArg Subtype.val h
              have hg1 : p₁.1.2 = g p₁.1.1 := (LinearMap.mem_graph_iff g p₁.1).mp p₁.2.2
              have hg2 : p₂.1.2 = g p₂.1.1 := (LinearMap.mem_graph_iff g p₂.1).mp p₂.2.2
              exact Subtype.ext (Prod.ext hfst (by rw [hg1, hg2, hfst]))
            have hle_bot := LinearMap.finrank_le_finrank_of_injective heV_inj
            rw [hbot, finrank_bot] at hle_bot
            omega
          have hpos := (linearSetWeight_pos_iff_mem_linearSet U (mk K v hv)).mpr hP₀
          omega
        have hrange_ne_top : LinearMap.range Fmap ≠ ⊤ := by
          intro htop
          have hrn := LinearMap.finrank_range_add_finrank_ker Fmap
          rw [htop, finrank_top] at hrn
          have hker0 : Module.finrank (ZMod 2) (LinearMap.ker Fmap) = 0 := by omega
          exact hker_ne (Submodule.finrank_eq_zero.mp hker0)
        obtain ⟨c, hc⟩ : ∃ c : K, c ∉ LinearMap.range Fmap := by
          by_contra! hall
          exact hrange_ne_top (Submodule.eq_top_iff'.mpr hall)
        let w : Fin 3 → K := ![c, v.2, v.1]
        have hw12 : (w 1, w 2) ≠ (0, 0) := fun h ↦ hv
          (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        have hw : w ≠ 0 := fun h ↦ hw12 (Prod.ext (congr_fun h 1) (congr_fun h 2))
        refine ⟨mk K w hw, ?_⟩
        rw [hline_other_size w hw hw12]
        have hD_eq : mk K (w 2, w 1) (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h)
            (congrArg Prod.fst h))) = mk K v hv := rfl
        rw [ite_eq_left (hD_eq ▸ hP₀)]
        have hno_sol : ¬ ∃ x₀ : K, w 0 + x₀ * w 1 + g x₀ * w 2 = 0 := by
          rintro ⟨x₀, hx₀⟩
          apply hc
          refine ⟨x₀, ?_⟩
          change x₀ * v.2 + g x₀ * v.1 = c
          change c + x₀ * v.2 + g x₀ * v.1 = 0 at hx₀
          have hadd := sub_eq_add_zmod2 c (x₀ * v.2 + g x₀ * v.1)
          exact (sub_eq_zero.mp (by rw [hadd]; linear_combination hx₀)).symm
        exact ite_eq_right hno_sol
      · exact ⟨lineXZero K, hcard_XZero⟩
      · by_cases huniv : linearSet K U = Set.univ
        · rw [ite_eq_left huniv] at h2; exact False.elim h2
        · rw [ite_eq_right huniv, Set.mem_singleton_iff] at h2
          rcases h2 with rfl
          have hexD : ∃ D : ℙ K (K × K), D ∉ linearSet K U := by
            by_contra! hall; exact huniv (Set.eq_univ_iff_forall.mpr hall)
          obtain ⟨D, hDL⟩ := hexD
          induction D using Projectivization.ind with | h v hv =>
          let w : Fin 3 → K := ![0, v.2, v.1]
          have hw12 : (w 1, w 2) ≠ (0, 0) := fun h ↦ hv
            (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          have hw : w ≠ 0 := fun h ↦ hw12 (Prod.ext (congr_fun h 1) (congr_fun h 2))
          refine ⟨mk K w hw, ?_⟩
          rw [hline_other_size w hw hw12]
          exact ite_eq_right hDL
      · induction P using Projectivization.ind with | h v hv =>
        let w : Fin 3 → K := ![0, v.2, v.1]
        have hw12 : (w 1, w 2) ≠ (0, 0) := fun h ↦ hv
          (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        have hw : w ≠ 0 := fun h ↦ hw12 (Prod.ext (congr_fun h 1) (congr_fun h 2))
        refine ⟨mk K w hw, ?_⟩
        rw [hline_other_size w hw hw12]
        have hD_eq : mk K (w 2, w 1) (fun h ↦ hw12 (Prod.ext (congrArg Prod.snd h)
            (congrArg Prod.fst h))) = mk K v hv := rfl
        rw [ite_eq_left (hD_eq ▸ hPU)]
        exact ite_eq_left ⟨0, by simp [w, map_zero]⟩
  exact ⟨heven, hfull_card, hspec⟩

end TranslationSetLemma

/-! ### 3. Erratum Counterexample for `x ∈ Kˣ` vs `x : K` -/

section ErratumCounterexample

/-- **Counterexample to the literal $x \in \mathbb{F}_q^*$ restriction in
`lem:translationset` (`main.tex` line 691, `arXiv:2511.20057v1`)**:
over $K = \mathbb{F}_4$ with $g = 0$ ($|L_g| = 1$, $q = 4$), replacing $x \in K$ by $x \in K^\times$
produces a set $\mathcal{S}^* \cup \mathcal{S}_\infty$ of cardinality $7 \ne 2q + 1 - |L_g| = 8$
that fails the even-type property (the line $Y = 0$ meets it in the single point
$\langle(0, 0, 1)\rangle_K$, and the line $Z = 0$ meets it in $3$ points). -/
theorem lem_translationset_kstar_counterexample :
    let K := GaloisField 2 2
    let _ := Configuration.ofField.projectivePlane K
    let g : K →ₗ[ZMod 2] K := 0
    let Sstar : Set (ℙ K (Fin 3 → K)) :=
      {P | ∃ x : K, x ≠ 0 ∧ mk K ![1, x, g x] (by intro h; exact one_ne_zero (congr_fun h 0)) = P}
    let Bbad := Sstar ∪ translationInfinitySet g
    Bbad.ncard ≠ 2 * Nat.card K + 1 - (linearSet K (LinearMap.graph g)).ncard ∧
      ¬ IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) Bbad := by
  classical
  let K := GaloisField 2 2
  let _ := Configuration.ofField.projectivePlane K
  let g : K →ₗ[ZMod 2] K := 0
  let Sstar : Set (ℙ K (Fin 3 → K)) :=
    {P | ∃ x : K, x ≠ 0 ∧ mk K ![1, x, g x] (by intro h; exact one_ne_zero (congr_fun h 0)) = P}
  let Bbad := Sstar ∪ translationInfinitySet g
  let P₀ : ℙ K (Fin 3 → K) :=
    mk K ![1, 0, g 0] (by intro h; exact one_ne_zero (congr_fun h 0))
  have hP₀_not : P₀ ∉ Sstar := by
    rintro ⟨x, hx0, hEq⟩
    rw [mk_eq_mk_iff'] at hEq
    obtain ⟨c, hc⟩ := hEq
    have hc0 : c = 1 := by simpa using congr_fun hc 0
    subst hc0
    exact hx0 (by simpa using (congr_fun hc 1).symm)
  have hS_ins : insert P₀ Sstar = translationAffineSet g := by
    ext P
    simp only [Set.mem_insert_iff, mem_translationAffineSet_iff, Sstar, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨x, _, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      by_cases hx0 : x = 0
      · subst hx0; exact Or.inl rfl
      · exact Or.inr ⟨x, hx0, rfl⟩
  have hL_set : linearSet K (LinearMap.graph g) = {ptZero K} := by
    ext P
    simp only [Set.mem_singleton_iff, mem_linearSet_iff]
    constructor
    · rintro ⟨⟨x, y⟩, hy, hxy0, rfl⟩
      have hy0 : y = 0 := (LinearMap.mem_graph_iff g (x, y)).mp hy
      subst hy0
      have hx0 : x ≠ 0 := fun h ↦ hxy0 (Prod.ext h rfl)
      rw [ptZero_def, mk_eq_mk_iff']
      exact ⟨x, Prod.ext (by simp) (by simp)⟩
    · rintro rfl
      refine ⟨(1, 0), (LinearMap.mem_graph_iff g (1, 0)).mpr (map_zero g).symm,
        fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_⟩
      rw [ptZero_def]
  have hL_card : (linearSet K (LinearMap.graph g)).ncard = 1 := by
    rw [hL_set, Set.ncard_singleton]
  have hK_card : Nat.card K = 4 := (GaloisField.card 2 2 two_ne_zero).trans (by norm_num)
  have hBgood := (translationEvenSet_isEvenType_and_sizes g).2.1
  have hBgood_card : (translationEvenSet g).ncard = 8 := by
    rw [hBgood, hK_card, hL_card]
  have hP₀_not_inf : P₀ ∉ translationInfinitySet g := fun h ↦ by
    have hPX := (mem_translationInfinitySet_iff.mp h).1
    rw [orthogonal_lineXZero_mk_iff] at hPX
    exact one_ne_zero hPX
  have hBbad_ins : insert P₀ Bbad = translationEvenSet g := by
    ext P
    simp only [Bbad, Set.mem_insert_iff, Set.mem_union, mem_translationEvenSet_iff, ← hS_ins]
    tauto
  have hBbad_card : Bbad.ncard = 7 := by
    have hnot : P₀ ∉ Bbad := fun (h : P₀ ∈ Sstar ∪ translationInfinitySet g) ↦
      h.elim hP₀_not hP₀_not_inf
    have hins := Set.ncard_insert_of_notMem hnot (Set.toFinite Bbad)
    rw [hBbad_ins, hBgood_card] at hins
    omega
  refine ⟨?_, ?_⟩
  · change Bbad.ncard ≠ 2 * Nat.card K + 1 - (linearSet K (LinearMap.graph g)).ncard
    rw [hBbad_card, hK_card, hL_card]
    omega
  · intro hev
    let lY : ℙ K (Fin 3 → K) := mk K ![0, 1, 0] (by simp)
    have hlY := hev lY
    let P_inf : ℙ K (Fin 3 → K) := mk K ![0, 0, 1] (by simp)
    have h_inter : {p : ℙ K (Fin 3 → K) | p ∈ Bbad ∧ p ∈ lY} = {P_inf} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bbad, Set.mem_union]
      constructor
      · rintro ⟨⟨x, hx0, rfl⟩ | hInf, hPl⟩
        · exfalso
          rw [Configuration.ofField.mem_iff, orthogonal_mk_iff _ (by simp)] at hPl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero] at hPl
          exact hx0 hPl
        · obtain ⟨hPX, _⟩ := mem_translationInfinitySet_iff.mp hInf
          obtain ⟨y, z, hyz, rfl⟩ := exists_mk_lineXZero hPX
          rw [Configuration.ofField.mem_iff, orthogonal_mk_iff _ (by simp)] at hPl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, zero_add, add_zero] at hPl
          have hz0 : z ≠ 0 := fun hz ↦ hyz (Prod.ext hPl hz)
          rw [mk_eq_mk_iff']
          refine ⟨z, ?_⟩
          ext i; fin_cases i
          · dsimp only [Pi.smul_apply, smul_eq_mul, P_inf]; simp
          · dsimp only [Pi.smul_apply, smul_eq_mul, P_inf]; simp [hPl]
          · dsimp only [Pi.smul_apply, smul_eq_mul, P_inf]; simp
      · rintro rfl
        refine ⟨Or.inr ?_, ?_⟩
        · rw [mem_translationInfinitySet_iff, orthogonal_lineXZero_mk_iff]
          refine ⟨rfl, fun ⟨x, hx0, hEq⟩ ↦ ?_⟩
          rw [mk_eq_mk_iff'] at hEq
          obtain ⟨c, hc⟩ := hEq
          have hc1 : c * 0 = x := by simpa using congr_fun hc 1
          exact hx0 (by simpa using hc1.symm)
        · rw [Configuration.ofField.mem_iff, orthogonal_mk_iff _ (by simp)]
          simp
    rw [h_inter, Set.ncard_singleton] at hlY
    exact Nat.not_even_one hlY

end ErratumCounterexample

/-! ### 4. Even Sets with Few and Many Intersection Sizes -/

section EvenSetConstructions

private lemma exists_line_card_eq_of_isLinearEquiv {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (U : Submodule (ZMod 2) (K × K))
    (heq : ∃ (e : (K × K) ≃ₗ[K] (K × K)) (g : K →ₗ[ZMod 2] K),
      U.map (e.restrictScalars (ZMod 2)).toLinearMap = LinearMap.graph g) :
    let _ := Configuration.ofField.projectivePlane K
    ∃ B : Set (ℙ K (Fin 3 → K)),
      IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) B ∧
      B.ncard = 2 * Nat.card K + 1 - (linearSet K U).ncard ∧
      {n : ℕ | ∃ l : ℙ K (Fin 3 → K), {p : ℙ K (Fin 3 → K) | p ∈ B ∧ p ∈ l}.ncard = n} =
        {0, Nat.card K + 1 - (linearSet K U).ncard} ∪
          (if linearSet K U = Set.univ then ∅ else {2}) ∪
          {n : ℕ | ∃ P ∈ linearSet K U, n = 2 ^ linearSetWeight K U P} := by
  let _ := Configuration.ofField.projectivePlane K
  obtain ⟨e, g, hmap⟩ := heq
  obtain ⟨heven, hcard, hspec⟩ := translationEvenSet_isEvenType_and_sizes g
  have himg : mapEquiv e '' linearSet K U = linearSet K (LinearMap.graph g) := by
    rw [linearSet_map_linearEquiv, hmap]
  have hL_card : (linearSet K (LinearMap.graph g)).ncard = (linearSet K U).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (mapEquiv e).injective]
  have huniv_iff : linearSet K (LinearMap.graph g) = Set.univ ↔ linearSet K U = Set.univ := by
    rw [← himg]
    constructor
    · intro h
      ext P
      simp only [Set.mem_univ, iff_true]
      have hmem : mapEquiv e P ∈ mapEquiv e '' linearSet K U := h.symm ▸ Set.mem_univ _
      obtain ⟨Q, hQU, hQeq⟩ := hmem
      rwa [← (mapEquiv e).injective hQeq]
    · intro h
      rw [h, Set.image_univ_of_surjective (mapEquiv e).surjective]
  have hwt_set : {n : ℕ | ∃ P ∈ linearSet K (LinearMap.graph g),
      n = 2 ^ linearSetWeight K (LinearMap.graph g) P} =
      {n : ℕ | ∃ P ∈ linearSet K U, n = 2 ^ linearSetWeight K U P} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [← himg, Set.mem_image] at hQ
      obtain ⟨P, hPU, rfl⟩ := hQ
      refine ⟨P, hPU, ?_⟩
      rw [← hmap, linearSetWeight_map_linearEquiv]
    · rintro ⟨P, hPU, rfl⟩
      refine ⟨mapEquiv e P, ?_, ?_⟩
      · rw [← himg]; exact Set.mem_image_of_mem _ hPU
      · rw [← hmap, linearSetWeight_map_linearEquiv]
  refine ⟨translationEvenSet g, heven, ?_, ?_⟩
  · rwa [hL_card] at hcard
  · simp only [hspec, hL_card, huniv_iff, hwt_set]

private lemma frobenius_linearSetWeightEnum {K₀ : Type*} [Field K₀] [Finite K₀]
    [Algebra (ZMod 2) K₀] {r : ℕ} (hK₀_deg : Module.finrank (ZMod 2) K₀ = r) :
    linearSetWeightEnum K₀ (LinearMap.graph (FiniteField.frobeniusLinearMap (ZMod 2) K₀)) =
      Polynomial.C (2 ^ r - 1) * Polynomial.X := by
  classical
  have _ : Fintype K₀ := Fintype.ofFinite _
  let f : K₀ →ₗ[ZMod 2] K₀ := FiniteField.frobeniusLinearMap (ZMod 2) K₀
  have hnotinf : ptInfty K₀ ∉ linearSet K₀ (LinearMap.graph f) := by
    rw [ptInfty_def]
    exact mk_zero_one_notMem_linearSet_graph f
  have hwt1 : ∀ P ∈ linearSet K₀ (LinearMap.graph f),
      linearSetWeight K₀ (LinearMap.graph f) P = 1 := by
    intro P hP
    have hP_ne_inf : P ≠ ptInfty K₀ := fun h ↦ hnotinf (h ▸ hP)
    obtain ⟨d, rfl⟩ := exists_ptSlash_eq_of_ne_ptInfty hP_ne_inf
    rw [ptSlash_def] at hP ⊢
    obtain ⟨x₀, hx₀, hdiv⟩ := (mk_one_mem_linearSet_graph_iff f d).mp hP
    have hd_eq : f x₀ = d * x₀ := by rw [← hdiv, div_mul_cancel₀ _ hx₀]
    rw [linearSetWeight_graph_mk_one]
    have hker : LinearMap.ker (f - d • (LinearMap.id : K₀ →ₗ[ZMod 2] K₀)) =
        Submodule.span (ZMod 2) {x₀} := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, sub_eq_zero, Submodule.mem_span_singleton]
      have hfx₀ : x₀ ^ Fintype.card (ZMod 2) = d * x₀ := by
        dsimp only [f] at hd_eq
        rwa [FiniteField.frobeniusLinearMap_apply] at hd_eq
      have hd0 : d ≠ 0 := by
        intro hd0
        rw [hd0, zero_mul] at hfx₀
        exact hx₀ (eq_zero_of_pow_eq_zero hfx₀)
      refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · dsimp only [f] at hx
        rw [FiniteField.frobeniusLinearMap_apply] at hx
        have hpow : (x / x₀) ^ Nat.card (ZMod 2) ^ 1 = x / x₀ := by
          rw [pow_one, Nat.card_eq_fintype_card, div_pow, hx, hfx₀, mul_div_mul_left _ _ hd0]
        have hmemF : x / x₀ ∈ (⊥ : IntermediateField (ZMod 2) K₀) := by
          rw [← IntermediateField.frobeniusPow_one (ZMod 2) K₀, IntermediateField.mem_frobeniusPow]
          exact hpow
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmemF
        exact ⟨c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hx₀]⟩
      · dsimp only [f] at *
        rw [FiniteField.frobeniusLinearMap_apply, ← hc, Algebra.smul_def, mul_pow, ← map_pow,
          FiniteField.pow_card, hfx₀]
        ring
    rw [hker, finrank_span_singleton hx₀]
  have hL₀_card : (linearSet K₀ (LinearMap.graph f)).ncard = 2 ^ r - 1 := by
    have _ : Fintype (linearSet K₀ (LinearMap.graph f)) := Fintype.ofFinite _
    have hsum := sum_pow_linearSetWeight_sub_one (E := K₀) (LinearMap.graph f)
    have hcongr : ∑ P ∈ (linearSet K₀ (LinearMap.graph f)).toFinset,
        (Nat.card (ZMod 2) ^ linearSetWeight K₀ (LinearMap.graph f) P - 1) =
        ∑ _P ∈ (linearSet K₀ (LinearMap.graph f)).toFinset, 1 := by
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [hwt1 P (Set.mem_toFinset.mp hP), pow_one, Nat.card_zmod]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card' (linearSet K₀ (LinearMap.graph f)),
      finrank_linearMap_graph, hK₀_deg, Nat.card_zmod] at hsum
    exact hsum
  ext w
  rw [coeff_linearSetWeightEnum, Polynomial.coeff_C_mul_X]
  by_cases hw0 : w = 0
  · subst hw0; simp
  · rw [ite_eq_right hw0]
    by_cases hw1 : w = 1
    · rcases hw1 with rfl
      have hset : {P ∈ linearSet K₀ (LinearMap.graph f) |
          linearSetWeight K₀ (LinearMap.graph f) P = 1} =
          linearSet K₀ (LinearMap.graph f) := by
        ext P
        simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        exact hwt1 P
      rw [ite_eq_left rfl, hset, hL₀_card]
    · rw [ite_eq_right hw1]
      have hsub_fin : {P ∈ linearSet K₀ (LinearMap.graph f) |
          linearSetWeight K₀ (LinearMap.graph f) P = w}.Finite :=
        (Set.toFinite _).subset fun _ h ↦ h.1
      rw [Set.ncard_eq_zero hsub_fin, Set.eq_empty_iff_forall_notMem]
      rintro P ⟨hP, hPw⟩
      exact hw1 ((hwt1 P hP).symm.trans hPw).symm

/-- **Even sets with four intersection numbers (`cor:evensetfewweights`)**: for every $r \ge 1$
and $q = 2^{2r}$, there exists a set of even type $B$ in $\mathrm{PG}(2, q)$ of size
$q + 2\sqrt{q} - 2 = q + 2 \cdot 2^r - 2$ whose exact set of line intersection numbers is
$\{0, 2, 2^r, 2(2^r - 1)\}$. -/
theorem exists_evenTypeSet_fewWeights {r : ℕ} (hr : 1 ≤ r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K),
      let _ := Configuration.ofField.projectivePlane K
      Nat.card K = 2 ^ (2 * r) ∧
      ∃ B : Set (ℙ K (Fin 3 → K)),
        IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) B ∧
        B.ncard = Nat.card K + 2 * 2 ^ r - 2 ∧
        {n : ℕ | ∃ l : ℙ K (Fin 3 → K), {p : ℙ K (Fin 3 → K) | p ∈ B ∧ p ∈ l}.ncard = n} =
          {0, 2, 2 ^ r, 2 * (2 ^ r - 1)} := by
  classical
  have h2r_pos : 1 ≤ 2 * r := by omega
  obtain ⟨K, instFK, instFTK, instAK, hK_deg⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (n := 2 * r) h2r_pos
  have instFinK : Finite K := inferInstance
  let _ := Configuration.ofField.projectivePlane K
  let K₀ : IntermediateField (ZMod 2) K := IntermediateField.frobeniusPow (ZMod 2) K r
  have hK₀_deg : Module.finrank (ZMod 2) ↥K₀ = r :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hK_deg]; exact ⟨2, by ring⟩)
  have hK₀K : Module.finrank ↥K₀ K = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) ↥K₀ K
    rw [hK₀_deg, hK_deg] at hmul
    have hr_pos : 0 < r := by omega
    exact mul_left_cancel₀ hr_pos.ne' (hmul.trans (mul_comm 2 r))
  have hquad : Algebra.IsQuadraticExtension ↥K₀ K := ⟨hK₀K⟩
  obtain ⟨ξ, hξ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap (K := ↥K₀) (L := K)
  have _ : Finite ↥K₀ := Subtype.finite
  let f : ↥K₀ →ₗ[ZMod 2] ↥K₀ := FiniteField.frobeniusLinearMap (ZMod 2) ↥K₀
  have hWf : linearSetWeightEnum ↥K₀ (LinearMap.graph f) =
      Polynomial.C (2 ^ r - 1) * Polynomial.X :=
    frobenius_linearSetWeightEnum hK₀_deg
  let U : Submodule (ZMod 2) (K × K) := iteratedLiftSubmodule ↥K₀ f ξ
  have hU_dim : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) K :=
    finrank_iteratedLiftSubmodule hK₀K hξ f
  have hWE : linearSetWeightEnum K U =
      2 * Polynomial.X ^ r + Polynomial.C ((2 ^ r - 1) * (2 ^ r - 1)) * Polynomial.X := by
    rw [linearSetWeightEnum_iteratedLiftSubmodule hK₀K hξ f, hK₀_deg, hWf, ← mul_assoc, ← map_mul,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥K₀), Nat.card_zmod, hK₀_deg]
  have hK_card : Nat.card K = 2 ^ (2 * r) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod, hK_deg]
  have h2r_ge2 : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h22r : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
  have hLU_card : (linearSet K U).ncard = Nat.card K - 2 * 2 ^ r + 3 := by
    have hev := eval_one_linearSetWeightEnum (E := K) U
    rw [hWE] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_C] at hev
    have hpow_le : 2 * 2 ^ r ≤ Nat.card K := by rw [hK_card, h22r]; nlinarith
    have hsub1 : 2 + (2 ^ r - 1) * (2 ^ r - 1) = 2 ^ r * 2 ^ r - 2 * 2 ^ r + 3 := by
      have hsq_le : 2 * 2 ^ r ≤ 2 ^ r * 2 ^ r := by nlinarith
      zify [show 1 ≤ 2 ^ r by omega, hsq_le]
      ring
    rw [← hev, hK_card, h22r, hsub1]
  have hcard_proj : (Set.univ : Set (ℙ K (K × K))).ncard = Nat.card K + 1 := by
    rw [ncard_univ_eq_qSum, Module.finrank_prod, Module.finrank_self,
      qSum_succ, qSum_one, pow_one, add_comm]
  have hU_ne_univ : linearSet K U ≠ Set.univ := by
    intro huniv
    have hc : (linearSet K U).ncard = Nat.card K + 1 := by rw [huniv, hcard_proj]
    rw [hLU_card] at hc
    have hK4 : 4 ≤ Nat.card K := by rw [hK_card, h22r]; nlinarith
    omega
  have hpts_ne : (Set.univ \ linearSet K U : Set (ℙ K (K × K))).ncard ≥ 2 := by
    have hcomp : ((linearSet K U)ᶜ : Set (ℙ K (K × K))).ncard =
        Nat.card K + 1 - (linearSet K U).ncard := by
      rw [Set.ncard_compl, ← Set.ncard_univ (α := ℙ K (K × K)), hcard_proj]
    rw [Set.sdiff_eq, Set.univ_inter, hcomp, hLU_card]
    have h2r_le : 2 * 2 ^ r ≤ Nat.card K := by rw [hK_card, h22r]; nlinarith
    omega
  obtain ⟨P₀, hP₀, P₁, _, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp (by omega :
    1 < (Set.univ \ linearSet K U : Set (ℙ K (K × K))).ncard)
  have hgraph := exists_linearEquiv_eq_graph_of_notMem
    (by rw [Module.finrank_prod, Module.finrank_self]) hU_dim hP₀.2 hne.symm
  have heq_graph : ∃ (e : (K × K) ≃ₗ[K] (K × K)) (g : K →ₗ[ZMod 2] K),
      U.map (e.restrictScalars (ZMod 2)).toLinearMap = LinearMap.graph g := by
    obtain ⟨e, g, _, _, hg⟩ := hgraph
    exact ⟨e, g, hg⟩
  obtain ⟨B, heven, hB_card, hB_spec⟩ := exists_line_card_eq_of_isLinearEquiv U heq_graph
  have hB_card' : B.ncard = Nat.card K + 2 * 2 ^ r - 2 := by
    rw [hB_card, hLU_card]
    have h2r_le : 2 * 2 ^ r ≤ Nat.card K := by rw [hK_card, h22r]; nlinarith
    omega
  have hK1_sub : Nat.card K + 1 - (linearSet K U).ncard = 2 * (2 ^ r - 1) := by
    rw [hLU_card]
    have h2r_le : 2 * 2 ^ r ≤ Nat.card K := by rw [hK_card, h22r]; nlinarith
    omega
  have hwt_set : {n : ℕ | ∃ P ∈ linearSet K U, n = 2 ^ linearSetWeight K U P} = {2, 2 ^ r} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hPU, rfl⟩
      set w := linearSetWeight K U P
      have hw_pos : 0 < w := (linearSetWeight_pos_iff_mem_linearSet U P).mpr hPU
      have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff w) hWE
      rw [coeff_linearSetWeightEnum, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, ite_eq_right hw_pos.ne'] at hcoeff
      have hnz : {Q ∈ linearSet K U | linearSetWeight K U Q = w}.ncard ≠ 0 := by
        intro h0
        have hfin : {Q ∈ linearSet K U | linearSetWeight K U Q = w}.Finite :=
          (Set.toFinite _).subset fun _ h ↦ h.1
        have hemp := (Set.ncard_eq_zero hfin).mp h0
        have hPin : P ∈ {Q ∈ linearSet K U | linearSetWeight K U Q = w} := ⟨hPU, rfl⟩
        rw [hemp] at hPin
        exact hPin
      have hne0 : (2 * (if w = r then 1 else 0) +
          if w = 1 then (2 ^ r - 1) * (2 ^ r - 1) else 0) ≠ 0 := hcoeff ▸ hnz
      by_cases hwr : w = r
      · right; rw [hwr]
      · by_cases hw1' : w = 1
        · left; rw [hw1', pow_one]
        · exfalso; apply hne0; simp [hwr, hw1']
    · rintro (rfl | rfl)
      · have hw1_nz : {Q ∈ linearSet K U | linearSetWeight K U Q = 1}.ncard ≠ 0 := by
          have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff 1) hWE
          rw [coeff_linearSetWeightEnum, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X] at hcoeff
          simp only [one_ne_zero, ↓reduceIte] at hcoeff
          have hprod_pos : 0 < (2 ^ r - 1) * (2 ^ r - 1) := Nat.mul_pos (by omega) (by omega)
          have hne0 : (2 * (if (1 : ℕ) = r then 1 else 0) + (2 ^ r - 1) * (2 ^ r - 1)) ≠ 0 := by
            omega
          exact hcoeff.symm ▸ hne0
        obtain ⟨P, hPU, hPw⟩ := Set.nonempty_of_ncard_ne_zero hw1_nz
        exact ⟨P, hPU, by rw [hPw, pow_one]⟩
      · refine ⟨ptZero K, ?_, ?_⟩
        · rw [← linearSetWeight_pos_iff_mem_linearSet, linearSetWeight_iteratedLiftSubmodule_ptZero,
            hK₀_deg]
          omega
        · rw [linearSetWeight_iteratedLiftSubmodule_ptZero, hK₀_deg]
  have hB_spec' : {n : ℕ | ∃ l : ℙ K (Fin 3 → K),
      {p : ℙ K (Fin 3 → K) | p ∈ B ∧ p ∈ l}.ncard = n} =
      {0, 2, 2 ^ r, 2 * (2 ^ r - 1)} := by
    rw [hB_spec, ite_eq_right hU_ne_univ, hK1_sub, hwt_set]
    ext n
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact ⟨K, instFK, instFinK, instAK, hK_card, B, heven, hB_card', hB_spec'⟩

/-- **Even sets with many intersection numbers (`cor:evenset`)**: for every $m \ge 1$ and
$q = 2^{2^m}$, letting $L_{\mathrm{size}} = \prod_{i=0}^{m-1} (2^{2^i} - 1) +
2 \sum_{k=0}^{m-1} \prod_{i=k+1}^{m-1} (2^{2^i} - 1)$, there exists a set of even type $B$ in
$\mathrm{PG}(2, q)$ of size $2q + 1 - L_{\mathrm{size}}$ whose exact set of line intersection
numbers is $\{0, 2, q + 1 - L_{\mathrm{size}}\} \cup \{2^{2^k} \mid 1 \le k < m\}$. -/
theorem exists_evenTypeSet_manyWeights {m : ℕ} (hm : 1 ≤ m) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K),
      let _ := Configuration.ofField.projectivePlane K
      let Lsize := (∏ i ∈ Finset.Ico 0 m, (2 ^ 2 ^ i - 1)) +
        2 * ∑ k ∈ Finset.Ico 0 m, ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1)
      Nat.card K = 2 ^ (2 ^ m) ∧
      ∃ B : Set (ℙ K (Fin 3 → K)),
        IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) B ∧
        B.ncard = 2 * Nat.card K + 1 - Lsize ∧
        {n : ℕ | ∃ l : ℙ K (Fin 3 → K), {p : ℙ K (Fin 3 → K) | p ∈ B ∧ p ∈ l}.ncard = n} =
          {0, 2, Nat.card K + 1 - Lsize} ∪
            {n : ℕ | ∃ k ∈ Finset.Ico 1 m, n = 2 ^ (2 ^ k)} := by
  classical
  obtain ⟨K, instFK, instFinK, instAK, g, hK_deg, _, _, hw1, hwk, hwother, hL_card⟩ :=
    exists_manyWeights_zmod_two hm
  let _ := Configuration.ofField.projectivePlane K
  let U := LinearMap.graph g
  let Lsize := (∏ i ∈ Finset.Ico 0 m, (2 ^ 2 ^ i - 1)) +
    2 * ∑ k ∈ Finset.Ico 0 m, ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1)
  have hK_card : Nat.card K = 2 ^ (2 ^ m) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod, hK_deg]
  obtain ⟨heven, hB_card, hB_spec⟩ := translationEvenSet_isEvenType_and_sizes g
  have hL_lt : (linearSet K U).ncard < Nat.card K + 1 := by
    rw [hL_card, hK_card]
    have hsum_le := ncard_linearSet_le_sum_pow (E := K) U
    rw [finrank_linearMap_graph, hK_deg, Nat.card_zmod] at hsum_le
    have hgeom : ∑ i ∈ Finset.range (2 ^ m), 2 ^ i = 2 ^ (2 ^ m) - 1 := by
      have hz : ((∑ i ∈ Finset.range (2 ^ m), (2 : ℤ) ^ i) * (2 - 1) : ℤ) =
          (2 : ℤ) ^ (2 ^ m) - 1 := geom_sum_mul (2 : ℤ) (2 ^ m)
      have hz' : (∑ i ∈ Finset.range (2 ^ m), (2 : ℤ) ^ i : ℤ) = (2 : ℤ) ^ (2 ^ m) - 1 := by
        linarith
      have hpow_pos : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ 2 (by omega)
      zify [hpow_pos]
      simpa using hz'
    rw [hL_card] at hsum_le
    have hpow_pos : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hU_ne_univ : linearSet K U ≠ Set.univ := fun huniv ↦ by
    have hc : (linearSet K U).ncard = Nat.card K + 1 := by
      rw [huniv, ncard_univ_eq_qSum, Module.finrank_prod, Module.finrank_self,
        qSum_succ, qSum_one, pow_one, add_comm]
    omega
  have hwt_set : {n : ℕ | ∃ P ∈ linearSet K U, n = 2 ^ linearSetWeight K U P} =
      {2} ∪ {n : ℕ | ∃ k ∈ Finset.Ico 1 m, n = 2 ^ (2 ^ k)} := by
    ext n
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, hPU, rfl⟩
      by_cases hw1_eq : linearSetWeight K U P = 1
      · left; rw [hw1_eq, pow_one]
      · by_cases hwk_ex : ∃ k ∈ Finset.Ico 1 m, linearSetWeight K U P = 2 ^ k
        · obtain ⟨k, hk, hwk_eq⟩ := hwk_ex
          right; exact ⟨k, hk, by rw [hwk_eq]⟩
        · exfalso
          push Not at hwk_ex
          have h0 := hwother (linearSetWeight K U P) hw1_eq hwk_ex
          have hfin : {Q ∈ linearSet K U |
              linearSetWeight K U Q = linearSetWeight K U P}.Finite :=
            (Set.toFinite _).subset fun _ h ↦ h.1
          have hemp := (Set.ncard_eq_zero hfin).mp h0
          have hPin : P ∈ {Q ∈ linearSet K U |
              linearSetWeight K U Q = linearSetWeight K U P} := ⟨hPU, rfl⟩
          rw [hemp] at hPin
          exact hPin
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · have hprod_pos : 0 < 3 * ∏ i ∈ Finset.Ico 1 m, (2 ^ 2 ^ i - 1) := by
          refine Nat.mul_pos (by omega) (Finset.prod_pos fun i hi ↦ ?_)
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have h2i : 2 ≤ 2 ^ i := calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi1
          have h4 : 4 ≤ 2 ^ 2 ^ i := calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right (by omega) h2i
          omega
        have hw1_nz : {P ∈ linearSet K U | linearSetWeight K U P = 1}.ncard ≠ 0 :=
          hw1 ▸ hprod_pos.ne'
        obtain ⟨P, hPU, hPw⟩ := Set.nonempty_of_ncard_ne_zero hw1_nz
        exact ⟨P, hPU, by rw [hPw, pow_one]⟩
      · have hprod_pos : 0 < 2 * ∏ i ∈ Finset.Ico (k + 1) m, (2 ^ 2 ^ i - 1) := by
          refine Nat.mul_pos (by omega) (Finset.prod_pos fun i hi ↦ ?_)
          have hi1 : 1 ≤ i := by have := (Finset.mem_Ico.mp hi).1; omega
          have h2i : 2 ≤ 2 ^ i := calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi1
          have h4 : 4 ≤ 2 ^ 2 ^ i := calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right (by omega) h2i
          omega
        have hwk_nz : {P ∈ linearSet K U | linearSetWeight K U P = 2 ^ k}.ncard ≠ 0 :=
          (hwk k hk) ▸ hprod_pos.ne'
        obtain ⟨P, hPU, hPw⟩ := Set.nonempty_of_ncard_ne_zero hwk_nz
        exact ⟨P, hPU, by rw [hPw]⟩
  refine ⟨K, instFK, instFinK, instAK, hK_card, translationEvenSet g, heven, ?_, ?_⟩
  · change (translationEvenSet g).ncard = 2 * Nat.card K + 1 - Lsize
    exact hB_card.trans (by rw [hL_card])
  · rw [hB_spec, ite_eq_right hU_ne_univ, hwt_set, hL_card]
    ext n
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    tauto

end EvenSetConstructions

/-! ### 5. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness for `translationEvenSet_isEvenType_and_sizes` at
$K = \mathbb{F}_4$, $g(x) = x^2$. -/
theorem translationset_nonvacuity :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K) (g : K →ₗ[ZMod 2] K),
      let _ := Configuration.ofField.projectivePlane K
      IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) (translationEvenSet g) ∧
      (translationEvenSet g).ncard = 6 ∧
      {n : ℕ | ∃ l : ℙ K (Fin 3 → K),
          {p : ℙ K (Fin 3 → K) | p ∈ translationEvenSet g ∧ p ∈ l}.ncard = n} = {0, 2} := by
  let K := GaloisField 2 2
  let _ := Configuration.ofField.projectivePlane K
  have hK_deg : Module.finrank (ZMod 2) K = 2 := GaloisField.finrank (p := 2) (n := 2) (by decide)
  have hK_card : Nat.card K = 4 := (GaloisField.card 2 2 two_ne_zero).trans (by norm_num)
  let g := FiniteField.frobeniusLinearMap (ZMod 2) K
  obtain ⟨_, _, hwt1, hL_card, _⟩ := frobeniusLinearMap_quadratic_weightEnum hK_deg
  have hL_card3 : (linearSet K (LinearMap.graph g)).ncard = 3 := by
    rw [hL_card, Nat.card_zmod]
  obtain ⟨heven, hcard, hspec⟩ := translationEvenSet_isEvenType_and_sizes g
  have hne_univ : linearSet K (LinearMap.graph g) ≠ Set.univ := fun huniv ↦ by
    have h5 : (linearSet K (LinearMap.graph g)).ncard = 5 := by
      rw [huniv, ncard_univ_eq_qSum, Module.finrank_prod, Module.finrank_self,
        qSum_succ, qSum_one, pow_one, add_comm, hK_card]
    omega
  refine ⟨K, inferInstance, inferInstance, inferInstance, g, heven, ?_, ?_⟩
  · rw [hcard, hK_card, hL_card3]
  · rw [hspec, hK_card, hL_card3, ite_eq_right hne_univ]
    have hwt_set : {n : ℕ | ∃ P ∈ linearSet K (LinearMap.graph g),
        n = 2 ^ linearSetWeight K (LinearMap.graph g) P} = {2} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, hP, rfl⟩
        rw [hwt1 P hP, pow_one]
      · rintro rfl
        have hne_emp : (linearSet K (LinearMap.graph g)).Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨P, hP⟩ := hne_emp
        exact ⟨P, hP, by rw [hwt1 P hP, pow_one]⟩
    rw [hwt_set]
    ext n
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- Concrete non-vacuity witness for `exists_evenTypeSet_fewWeights` at $r = 2$ ($q = 16$),
exhibiting a $22$-point set of even type in $\mathrm{PG}(2, 16)$ with intersection numbers
$\{0, 2, 4, 6\}$. -/
theorem evensetfewweights_r_two_witness :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K),
      let _ := Configuration.ofField.projectivePlane K
      Nat.card K = 16 ∧
      ∃ B : Set (ℙ K (Fin 3 → K)),
        IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) B ∧
        B.ncard = 22 ∧
        {n : ℕ | ∃ l : ℙ K (Fin 3 → K), {p : ℙ K (Fin 3 → K) | p ∈ B ∧ p ∈ l}.ncard = n} =
          {0, 2, 4, 6} := by
  obtain ⟨K, instFK, instFinK, instAK, hK_card, B, heven, hB_card, hB_spec⟩ :=
    exists_evenTypeSet_fewWeights (r := 2) (by omega)
  have hK16 : Nat.card K = 16 := hK_card.trans (by norm_num)
  rw [hK16] at hB_card
  norm_num at hB_card hB_spec
  exact ⟨K, instFK, instFinK, instAK, hK16, B, heven, hB_card, hB_spec⟩

/-- Concrete non-vacuity witness for `exists_evenTypeSet_manyWeights` at $m = 2$ ($q = 16$),
exhibiting a $22$-point set of even type in $\mathrm{PG}(2, 16)$ with intersection numbers
$\{0, 2, 4, 6\}$. -/
theorem evenset_m_two_witness :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K),
      let _ := Configuration.ofField.projectivePlane K
      Nat.card K = 16 ∧
      ∃ B : Set (ℙ K (Fin 3 → K)),
        IsEvenTypeSet (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) B ∧
        B.ncard = 22 ∧
        {n : ℕ | ∃ l : ℙ K (Fin 3 → K), {p : ℙ K (Fin 3 → K) | p ∈ B ∧ p ∈ l}.ncard = n} =
          {0, 2, 4, 6} := by
  obtain ⟨K, instFK, instFinK, instAK, hK_card, B, heven, hB_card, hB_spec⟩ :=
    exists_evenTypeSet_manyWeights (m := 2) (by omega)
  have hL : (∏ i ∈ Finset.Ico 0 2, (2 ^ 2 ^ i - 1)) +
      2 * ∑ k ∈ Finset.Ico 0 2, ∏ i ∈ Finset.Ico (k + 1) 2, (2 ^ 2 ^ i - 1) = 11 := by
    decide
  have hIco1 : {n : ℕ | ∃ k ∈ Finset.Ico 1 2, n = 2 ^ (2 ^ k)} = {4} := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_Ico, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk1 : k = 1 := by omega
      subst hk1; norm_num
    · rintro rfl
      exact ⟨1, by omega, by norm_num⟩
  change Nat.card K = 2 ^ (2 ^ 2) at hK_card
  rw [show (2 ^ (2 ^ 2) : ℕ) = 16 by norm_num] at hK_card
  rw [hK_card, hL] at hB_card hB_spec
  rw [hIco1] at hB_spec
  norm_num at hB_card
  refine ⟨K, instFK, instFinK, instAK, hK_card, B, heven, hB_card, ?_⟩
  rw [hB_spec]
  ext n
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end NonVacuity

end Papers.arxiv_2511_20057
