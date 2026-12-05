module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Rings with $\Delta$-quasipolarity Property", arXiv:2509.13885 (v1),
   https://arxiv.org/abs/2509.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobson.DeltaRadical.CleanHierarchy
public import PaperLib.RingTheory.Jacobson.DeltaRadical.Defs
public import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse

/-!
# Basic Definitions, Counterexamples, and Hierarchy for $\Delta$-Quasipolar Rings

This module formalizes the foundational definitions, preliminary lemmas, uniqueness and
counterexample phenomena, and clean/quasipolar hierarchy connections from Section 1 and the
first half of Section 2 of Tugce Pekacar Calci and Serhat Emirhan Soycan, *"Rings with
$\Delta$-quasipolarity Property"* (`arXiv:2509.13885v1`).

## Main declarations

* `Papers.arxiv_2509_13885.deltaRadical`, `Papers.arxiv_2509_13885.commutant`,
  `Papers.arxiv_2509_13885.doubleCommutant`, `Papers.arxiv_2509_13885.IsQuasinilpotent`,
  `Papers.arxiv_2509_13885.IsDeltaSpectralIdempotent`,
  `Papers.arxiv_2509_13885.IsDeltaQuasipolarElem`,
  `Papers.arxiv_2509_13885.IsDeltaQuasipolarRing`,
  `Papers.arxiv_2509_13885.leftAnnihilator`, `Papers.arxiv_2509_13885.rightAnnihilator`.
* `Papers.arxiv_2509_13885.lemma_2_1_unit_mul_iff`,
  `Papers.arxiv_2509_13885.lemma_2_1_unit_closed`,
  `Papers.arxiv_2509_13885.lemma_2_1_subring`,
  `Papers.arxiv_2509_13885.lemma_2_1_ideal_iff`,
  `Papers.arxiv_2509_13885.lemma_2_1_pi`.
* `Papers.arxiv_2509_13885.lemma_2_2_quasinilpotent_subset_deltaRadical`.
* `Papers.arxiv_2509_13885.remark_2_4_unique_deltaSpectralIdempotent`,
  `Papers.arxiv_2509_13885.remark_2_4_counterexample`.
* `Papers.arxiv_2509_13885.example_2_5_1_mem_deltaRadical`,
  `Papers.arxiv_2509_13885.example_2_5_2_jQuasipolarRing`,
  `Papers.arxiv_2509_13885.example_2_5_3_neg_one_sub`.
* `Papers.arxiv_2509_13885.theorem_2_6_stronglyDeltaClean`,
  `Papers.arxiv_2509_13885.theorem_2_6_converse_abelian`,
  `Papers.arxiv_2509_13885.theorem_2_6_iff_of_abelian`.
* `Papers.arxiv_2509_13885.corollary_2_7_tfae`.
* `Papers.arxiv_2509_13885.example_2_8_triangular_zmod2`.
* `Papers.arxiv_2509_13885.corollary_2_9_1_uniquelyDeltaClean`,
  `Papers.arxiv_2509_13885.corollary_2_9_2_uniquelyClean`.

## Source correspondence

* `Rings_with__Delta_-quasipolarity_Property.tex`
  (`arXiv:2509.13885v1`):
  * Section 1 (lines 62–79): `deltaRadical`, `commutant`, `doubleCommutant`, `IsQuasinilpotent`.
  * Section 2, Lemma 2.1 (lines 88–97): `lemma_2_1_unit_mul_iff`, `lemma_2_1_unit_closed`,
    `lemma_2_1_subring`, `lemma_2_1_ideal_iff`, `lemma_2_1_pi`.
  * Section 2, Lemma 2.2 (lines 99–105): `lemma_2_2_quasinilpotent_subset_deltaRadical`.
  * Section 2, Definition 2.3 (lines 108–110): `IsDeltaSpectralIdempotent`,
    `IsDeltaQuasipolarElem`, `IsDeltaQuasipolarRing`, `def_2_3_isDeltaQuasipolarElem_iff`,
    `def_2_3_isDeltaQuasipolarRing_iff`.
  * Section 2, Remark 2.4 (lines 112–130): `remark_2_4_unique_deltaSpectralIdempotent`,
    `remark_2_4_counterexample`.
  * Section 2, Example 2.5 (`\label{example}`, lines 133–139): `example_2_5_1_mem_deltaRadical`,
    `example_2_5_2_jQuasipolarRing`, `example_2_5_3_neg_one_sub`.
  * Section 2, Theorem 2.6 (`\label{stdelta}`, lines 145–151): `theorem_2_6_stronglyDeltaClean`,
    `theorem_2_6_converse_abelian`, `theorem_2_6_iff_of_abelian`.
  * Section 2, Corollary 2.7 (`\label{TnR}`, lines 156–164): `corollary_2_7_tfae`.
  * Section 2, Example 2.8 (`\label{counterex}`, lines 171–173): `example_2_8_triangular_zmod2`.
  * Section 2, Corollary 2.9 (lines 177–184): `corollary_2_9_1_uniquelyDeltaClean`,
    `corollary_2_9_2_uniquelyClean`.

## Formalization notes

* In Section 2, Remark 2.4 (lines 112–130), the source states that $\Delta$-spectral idempotents
  need not be unique and claims that in $T_2(\mathbb{Z}_2)$ the matrix
  $a = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$ admits both $p_1 = a$ and
  $p_2 = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ as $\Delta$-spectral idempotents. In fact,
  $p_2 a = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix} \neq \begin{bmatrix} 1 & 0 \\ 0 & 0
  \end{bmatrix} = a p_2$, so $p_2 \notin \mathrm{comm}(a)$ (hence $p_2 \notin \mathrm{comm}^2(a)$)
  and $p_2$ is not a $\Delta$-spectral idempotent of $a$. Over any unital ring $R$, every element
  admits at most one $\Delta$-spectral idempotent (`remark_2_4_unique_deltaSpectralIdempotent`),
  while `remark_2_4_counterexample` explicitly verifies that $p_2$ fails to be a
  $\Delta$-spectral idempotent of $a$ in $T_2(\mathbb{Z}_2)$.
-/

public section

namespace Papers.arxiv_2509_13885

open PaperLib

/-! ### Section 1: Notation and Definitions on Canonical Carriers -/

section Definitions

variable {R : Type*} [Ring R]

variable (R) in
/-- The Leroy–Matczuk $\Delta$-radical $\Delta(R) = \{r \in R \mid \forall u \in U(R),\;
r + u \in U(R)\}$ realized as the canonical non-unital subring `Ring.deltaRadical R`. -/
abbrev deltaRadical : NonUnitalSubring R :=
  Ring.deltaRadical R

/-- The commutant $\mathrm{comm}(a) = \{x \in R \mid a x = x a\}$ of `a : R`. -/
abbrev commutant (a : R) : Subring R :=
  Ring.commutant a

/-- The double commutant $\mathrm{comm}^2(a) = \{y \in R \mid \forall x \in \mathrm{comm}(a),\;
x y = y x\}$ of `a : R`. -/
abbrev doubleCommutant (a : R) : Subring R :=
  Ring.doubleCommutant a

/-- Quasinilpotence of `a : R`: `1 + a * x` is a unit for every `x ∈ commutant a`. -/
abbrev IsQuasinilpotent (a : R) : Prop :=
  Ring.IsQuasinilpotent a

/-- An idempotent `p : R` is a $\Delta$-spectral idempotent of `a : R` if `p ∈ doubleCommutant a`
and `a + p ∈ deltaRadical R`. -/
abbrev IsDeltaSpectralIdempotent (a p : R) : Prop :=
  Ring.IsDeltaSpectralIdempotent a p

/-- An element `a : R` is $\Delta$-quasipolar if it admits a $\Delta$-spectral idempotent
`p : R`. -/
abbrev IsDeltaQuasipolarElem (a : R) : Prop :=
  Ring.IsDeltaQuasipolarElem a

variable (R) in
/-- A ring `R` is $\Delta$-quasipolar if every element of `R` is $\Delta$-quasipolar. -/
abbrev IsDeltaQuasipolarRing : Prop :=
  Ring.IsDeltaQuasipolarRing R

/-- The left annihilator $\mathrm{ann}_l(a) = \{x \in R \mid x a = 0\}$ of `a : R`, realized as
the canonical left ideal `Ring.elemLeftAnnihilator a`. -/
abbrev leftAnnihilator (a : R) : Submodule R R :=
  Ring.elemLeftAnnihilator a

/-- The right annihilator $\mathrm{ann}_r(a) = \{x \in R \mid a x = 0\}$ of `a : R`, realized as
the canonical right ideal `Ring.elemRightAnnihilator a`. -/
abbrev rightAnnihilator (a : R) : Submodule Rᵐᵒᵖ R :=
  Ring.elemRightAnnihilator a

end Definitions

/-! ### Section 2 (Part I): Preliminary Radical Lemmas, Definition, Remark 2.4, and Hierarchy -/

section PreliminaryLemmas

variable {R : Type*} [Ring R]

/-- **Lemma 2.1(1)**: `r ∈ deltaRadical R` iff `r * u + 1` is a unit for all units `u`, and
equivalently iff `u * r + 1` is a unit for all units `u`. -/
theorem lemma_2_1_unit_mul_iff {r : R} :
    (r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (r * u + 1)) ∧
      (r ∈ deltaRadical R ↔ ∀ u : R, IsUnit u → IsUnit (u * r + 1)) := by
  simp_rw [add_comm _ (1 : R)]
  exact ⟨Ring.mem_deltaRadical_iff_forall_isUnit_one_add_mul_right,
    Ring.mem_deltaRadical_iff_forall_isUnit_one_add_mul_left⟩

/-- **Lemma 2.1(2)**: for any `r ∈ deltaRadical R` and unit `u : R`, both `u * r` and `r * u`
belong to `deltaRadical R`. -/
theorem lemma_2_1_unit_closed {r u : R} (hr : r ∈ deltaRadical R) (hu : IsUnit u) :
    u * r ∈ deltaRadical R ∧ r * u ∈ deltaRadical R :=
  ⟨Ring.mul_mem_deltaRadical_of_isUnit_left hu hr,
   Ring.mul_mem_deltaRadical_of_isUnit_right hr hu⟩

/-- **Lemma 2.1(3)**: `deltaRadical R` is a (non-unital) subring of `R`: it contains `0` and is
closed under addition, subtraction, multiplication, and negation. -/
theorem lemma_2_1_subring :
    (0 : R) ∈ deltaRadical R ∧
      (∀ x y : R, x ∈ deltaRadical R → y ∈ deltaRadical R →
        x + y ∈ deltaRadical R ∧ x - y ∈ deltaRadical R ∧ x * y ∈ deltaRadical R) ∧
      (∀ x : R, x ∈ deltaRadical R → -x ∈ deltaRadical R) :=
  ⟨(deltaRadical R).zero_mem,
   fun _ _ hx hy ↦ ⟨(deltaRadical R).add_mem hx hy, (deltaRadical R).sub_mem hx hy,
     (deltaRadical R).mul_mem hx hy⟩,
   fun _ hx ↦ (deltaRadical R).neg_mem hx⟩

/-- **Lemma 2.1(4)**: `deltaRadical R` is a two-sided ideal of `R` if and only if
`deltaRadical R = (Ring.jacobson R).asNonUnitalSubring`. -/
theorem lemma_2_1_ideal_iff :
    (deltaRadical R).IsTwoSidedIdeal ↔ deltaRadical R = (Ring.jacobson R).asNonUnitalSubring := by
  dsimp only [deltaRadical]
  exact (Ring.deltaRadical_ideal_tfae (R := R)).out 3 4

/-- **Lemma 2.1(5)**: for any indexed family of rings `R i`, `f ∈ deltaRadical (∀ i, R i)` holds
if and only if `f i ∈ deltaRadical (R i)` for every `i`. -/
theorem lemma_2_1_pi {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {f : ∀ i, R i} :
    f ∈ deltaRadical (∀ i, R i) ↔ ∀ i, f i ∈ deltaRadical (R i) :=
  Ring.mem_deltaRadical_pi_iff

/-- **Lemma 2.2**: if every unit of `R` lies in the center `Subring.center R`, then
`Ring.quasinilpotentSet R ⊆ deltaRadical R`. -/
theorem lemma_2_2_quasinilpotent_subset_deltaRadical
    (hU : ∀ u : R, IsUnit u → u ∈ Subring.center R) :
    Ring.quasinilpotentSet R ⊆ (deltaRadical R : Set R) :=
  Ring.quasinilpotentSet_subset_deltaRadical_of_units_le_center hU

/-- **Definition 2.3 (elementwise)**: unfolding of `IsDeltaQuasipolarElem a`. -/
theorem def_2_3_isDeltaQuasipolarElem_iff {a : R} :
    IsDeltaQuasipolarElem a ↔
      ∃ p : R, IsIdempotentElem p ∧ p ∈ doubleCommutant a ∧ a + p ∈ deltaRadical R :=
  Ring.isDeltaQuasipolarElem_iff

/-- **Definition 2.3 (ringwise)**: unfolding of `IsDeltaQuasipolarRing R`. -/
theorem def_2_3_isDeltaQuasipolarRing_iff :
    IsDeltaQuasipolarRing R ↔ ∀ a : R, IsDeltaQuasipolarElem a :=
  Ring.isDeltaQuasipolarRing_iff

/-- **Uniqueness repair for Remark 2.4**: over any associative unital ring `R`, an element `a : R`
admits at most one $\Delta$-spectral idempotent. -/
theorem remark_2_4_unique_deltaSpectralIdempotent {a p q : R}
    (hp : IsDeltaSpectralIdempotent a p) (hq : IsDeltaSpectralIdempotent a q) :
    p = q :=
  hp.eq hq

/-- **Counterexample witness for Remark 2.4**: in $T_2(\mathbb{Z}_2)$, the matrix
$a = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$ has $p_1 = a$ as its unique $\Delta$-spectral
idempotent, whereas $p_2 = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ is idempotent with
$a + p_2 \in \Delta(T_2(\mathbb{Z}_2))$ yet does not commute with $a$ and is not a
$\Delta$-spectral idempotent of $a$. -/
theorem remark_2_4_counterexample :
    let T := Matrix.upperTriangularSubring (Fin 2) (ZMod 2)
    let a : T :=
      ⟨Matrix.single 0 0 1 + Matrix.single 0 1 1,
        T.add_mem (Matrix.single_mem_upperTriangularSubring le_rfl 1)
          (Matrix.single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1)⟩
    let p₂ : T := ⟨Matrix.single 0 0 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
    IsDeltaSpectralIdempotent a a ∧
      IsIdempotentElem p₂ ∧
      a + p₂ ∈ deltaRadical T ∧
      p₂ * a ≠ a * p₂ ∧
      ¬ IsDeltaSpectralIdempotent a p₂ := by
  intro T a p₂
  have hA00 : a.1 0 0 = 1 := by
    change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) +
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)) 0 0 = 1
    simp
  have hA11 : a.1 1 1 = 0 := by
    change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) +
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)) 1 1 = 0
    simp
  have hP00 : p₂.1 0 0 = 1 := by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) 0 0 = 1
    simp
  have hP11 : p₂.1 1 1 = 0 := by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) 1 1 = 0
    simp
  have ha_idem : IsIdempotentElem a := by
    have h10 : a.1 1 0 = 0 :=
      (Matrix.mem_upperTriangularSubring.mp a.2) (by decide : (0 : Fin 2) < 1)
    refine Subtype.ext ?_
    ext i j
    change (a.1 * a.1) i j = a.1 i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hA00, hA11, h10]
  have ha_add_a : a + a = 0 := by
    ext i j; exact CharTwo.add_self_eq_zero (a.1 i j)
  have hspec_a : IsDeltaSpectralIdempotent a a :=
    Ring.isDeltaSpectralIdempotent_iff.mpr
      ⟨ha_idem, Ring.self_mem_doubleCommutant a, ha_add_a ▸ (deltaRadical T).zero_mem⟩
  have hp₂_idem : IsIdempotentElem p₂ := Subtype.ext <| by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) * Matrix.single 0 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  have hap₂_mem : a + p₂ ∈ deltaRadical T := by
    rw [Matrix.mem_deltaRadical_upperTriangularSubring_fin_two_zmod_two_iff]
    refine ⟨?_, ?_⟩
    · change a.1 0 0 + p₂.1 0 0 = 0
      rw [hA00, hP00]; decide
    · change a.1 1 1 + p₂.1 1 1 = 0
      rw [hA11, hP11]; decide
  have hnot_comm : p₂ * a ≠ a * p₂ := by
    intro hcomm
    have h01 := congrFun (congrFun (congrArg Subtype.val hcomm) 0) 1
    change (p₂.1 * a.1) 0 1 = (a.1 * p₂.1) 0 1 at h01
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    dsimp only [a, p₂] at h01
    simp at h01
  have hnot_spec : ¬ IsDeltaSpectralIdempotent a p₂ := fun hspec ↦
    hnot_comm (Ring.mem_commutant_iff.mp
      (Ring.doubleCommutant_le_commutant a (Ring.isDeltaSpectralIdempotent_iff.mp hspec).2.1)).symm
  exact ⟨hspec_a, hp₂_idem, hap₂_mem, hnot_comm, hnot_spec⟩

/-- **Example 2.5(1)**: every element of `deltaRadical R` is $\Delta$-quasipolar (with
$\Delta$-spectral idempotent `0`). -/
theorem example_2_5_1_mem_deltaRadical {a : R} (ha : a ∈ deltaRadical R) :
    IsDeltaQuasipolarElem a :=
  Ring.isDeltaQuasipolarElem_iff.mpr
    ⟨0, IsIdempotentElem.zero, (doubleCommutant a).zero_mem, by simpa using ha⟩

/-- **Example 2.5(2)**: every $J$-quasipolar ring is $\Delta$-quasipolar. -/
theorem example_2_5_2_jQuasipolarRing [Ring.IsJQuasipolarRing R] :
    IsDeltaQuasipolarRing R :=
  Ring.IsJQuasipolarRing.toIsDeltaQuasipolarRing

/-- **Example 2.5(3)**: if `a : R` is $\Delta$-quasipolar, then `-1 - a` is $\Delta$-quasipolar. -/
theorem example_2_5_3_neg_one_sub {a : R} (ha : IsDeltaQuasipolarElem a) :
    IsDeltaQuasipolarElem (-1 - a) := by
  obtain ⟨p, hp_idem, hp_dc, hp_rad⟩ := Ring.isDeltaQuasipolarElem_iff.mp ha
  have hneg_a : -a - 1 = -1 - a := by abel
  have hp_dc' : 1 - p ∈ doubleCommutant (-1 - a) := by
    rw [← hneg_a]
    dsimp only [doubleCommutant]
    rw [Ring.doubleCommutant_sub_one, Ring.doubleCommutant_neg]
    exact (doubleCommutant a).sub_mem (doubleCommutant a).one_mem hp_dc
  have hsum : -1 - a + (1 - p) = -(a + p) := by abel
  exact Ring.isDeltaQuasipolarElem_iff.mpr
    ⟨1 - p, hp_idem.one_sub, hp_dc', hsum ▸ (deltaRadical R).neg_mem hp_rad⟩

/-- **Theorem 2.6 (forward)**: every $\Delta$-quasipolar ring is strongly $\Delta$-clean. -/
theorem theorem_2_6_stronglyDeltaClean [IsDeltaQuasipolarRing R] :
    Ring.IsStronglyDeltaCleanRing R :=
  Ring.IsDeltaQuasipolarRing.toIsStronglyDeltaCleanRing

/-- **Theorem 2.6 (converse over abelian rings)**: every abelian strongly $\Delta$-clean ring is
$\Delta$-quasipolar. -/
theorem theorem_2_6_converse_abelian [Ring.IsIdempotentCentral R]
    [Ring.IsStronglyDeltaCleanRing R] :
    IsDeltaQuasipolarRing R := by
  refine Ring.isDeltaQuasipolarRing_iff.mpr fun a ↦ ?_
  obtain ⟨p, d, hp_idem, hd_mem, _, hsum⟩ := Ring.isStronglyDeltaCleanElem_iff.mp
    (Ring.IsStronglyDeltaCleanRing.isStronglyDeltaCleanElem (a + 1))
  have hp_dc : 1 - p ∈ doubleCommutant a :=
    Ring.center_le_doubleCommutant a (Ring.IsIdempotentCentral.mem_subring_center hp_idem.one_sub)
  have hap : a + (1 - p) = d := by
    calc a + (1 - p) = (a + 1) - p := by abel
      _ = (p + d) - p := by rw [hsum]
      _ = d := add_sub_cancel_left p d
  exact Ring.isDeltaQuasipolarElem_iff.mpr ⟨1 - p, hp_idem.one_sub, hp_dc, hap ▸ hd_mem⟩

/-- **Theorem 2.6 (equivalence over abelian rings)**: over an abelian ring `R`, `R` is
$\Delta$-quasipolar if and only if `R` is strongly $\Delta$-clean. -/
theorem theorem_2_6_iff_of_abelian [Ring.IsIdempotentCentral R] :
    IsDeltaQuasipolarRing R ↔ Ring.IsStronglyDeltaCleanRing R :=
  ⟨fun _ ↦ theorem_2_6_stronglyDeltaClean, fun _ ↦ theorem_2_6_converse_abelian⟩

/-- **Corollary 2.7**: over an abelian ring `R`, $\Delta$-quasipolarity, strong
$\Delta$-cleanness, and unique cleanness are equivalent. -/
theorem corollary_2_7_tfae [Ring.IsIdempotentCentral R] :
    List.TFAE
      [IsDeltaQuasipolarRing R,
       Ring.IsStronglyDeltaCleanRing R,
       Ring.IsUniqueCleanRing R] := by
  tfae_have 1 ↔ 2 := by
    dsimp only [IsDeltaQuasipolarRing]; exact (Ring.abelian_deltaClean_tfae (R := R)).out 1 2
  tfae_have 2 ↔ 3 := (Ring.abelian_deltaClean_tfae (R := R)).out 2 4
  tfae_finish

/-- **Example 2.8**: $T_2(\mathbb{Z}_2)$ is $J$-quasipolar and $\Delta$-quasipolar, yet not
abelian and not uniquely clean. -/
theorem example_2_8_triangular_zmod2 :
    Ring.IsJQuasipolarRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      IsDeltaQuasipolarRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      ¬ Ring.IsIdempotentCentral (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      ¬ Ring.IsUniqueCleanRing (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) :=
  ⟨inferInstance,
   inferInstance,
   Matrix.not_isIdempotentCentral_upperTriangularSubring_fin_two_zmod_two,
   Matrix.not_isUniqueCleanRing_upperTriangularSubring_fin_two_zmod_two⟩

/-- **Corollary 2.9(1)**: every uniquely $\Delta$-clean ring is $\Delta$-quasipolar. -/
theorem corollary_2_9_1_uniquelyDeltaClean [Ring.IsUniquelyDeltaCleanRing R] :
    IsDeltaQuasipolarRing R :=
  Ring.IsJQuasipolarRing.toIsDeltaQuasipolarRing

/-- **Corollary 2.9(2)**: every uniquely clean ring is $\Delta$-quasipolar. -/
theorem corollary_2_9_2_uniquelyClean [Ring.IsUniqueCleanRing R] :
    IsDeltaQuasipolarRing R :=
  Ring.IsJQuasipolarRing.toIsDeltaQuasipolarRing

end PreliminaryLemmas

end Papers.arxiv_2509_13885
