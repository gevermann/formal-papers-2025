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

public import Papers.arxiv_2511_08494.Sentences
import all Papers.arxiv_2511_08494.Axioms

/-!
# Sound Geometric Theorems of `E_d`

This module derives ordered field arithmetic from `RCF1`–`RCF16` and proves all sound theorems of
Section 2 of the paper in arbitrary models `M ⊨ edTheory` using only standard Lean axioms:
`Axiom D6'`, ray and segment-point uniqueness, interior segment realization from Theorem 8,
Theorem 1 (`SSS → AAA`), Theorem 2 (`SAS`), Corollary 1 (isosceles base angles), Theorem 4
(similar triangles, conditional on Theorem 8), angle-doubling invariance, and Theorem 6 (interior
angle sum of a triangle via midpoints, including all degenerate cases).

## Main declarations

- `Papers.arxiv_2511_08494.edTheory_models_d6Prime`: `D6 → D6'` under `edTheory`.
- `Papers.arxiv_2511_08494.edTheory_ray_uniqueness`: ray point uniqueness via `D2` and `D5`.
- `Papers.arxiv_2511_08494.edTheory_segment_point_uniqueness`: segment point uniqueness.
- `Papers.arxiv_2511_08494.edTheory_interior_segment_of_triangleIneq`: interior segment point
  realization from `edTheory` and `thm8TriangleInequalitySentence`.
- `Papers.arxiv_2511_08494.edTheory_models_thm1SssAaa`: Theorem 1 (`SSS → AAA`).
- `Papers.arxiv_2511_08494.edTheory_models_thm2Sas`: Theorem 2 (`SAS`).
- `Papers.arxiv_2511_08494.edTheory_models_cor1Isosceles`: Corollary 1 (isosceles triangles).
- `Papers.arxiv_2511_08494.edTheory_models_thm4SimSssAaa_of_triangleIneq`: Theorem 4
  (`thm4SimSssAaaSentence`) from `edTheory` and `thm8TriangleInequalitySentence`.
- `Papers.arxiv_2511_08494.geomAngleCong_double`: invariance of angle under doubling sides.
- `Papers.arxiv_2511_08494.edTheory_models_thm6InteriorAngleSum`: Theorem 6 (interior angle
  sum).
-/

public section

namespace Papers.arxiv_2511_08494

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

section RcfHelpers

private lemma rcf_mem_left {φ : edLang.MSSentence}
    (h : φ ∈ ({ rcf1Sentence, rcf2Sentence, rcf3Sentence, rcf4Sentence, rcf5Sentence,
      rcf6Sentence, rcf7Sentence, rcf8Sentence, rcf9Sentence, rcf10Sentence, rcf11Sentence,
      rcf12Sentence, rcf13Sentence, rcf14Sentence, rcf15Sentence, rcf16Sentence } :
      Set edLang.MSSentence)) : φ ∈ rcfTheory :=
  Set.mem_union_left _ h

private lemma rcf_add_assoc {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y z : M .num) :
    geomAdd x (geomAdd y z) = geomAdd (geomAdd x y) z :=
  (realize_rcf1Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y z

private lemma rcf_zero_add {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomAdd geomZero x = x :=
  (realize_rcf2Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x

private lemma rcf_exists_neg {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : ∃ y : M .num, geomAdd x y = geomZero :=
  (realize_rcf3Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x

private lemma rcf_add_comm {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y : M .num) : geomAdd x y = geomAdd y x :=
  (realize_rcf4Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y

private lemma rcf_mul_one {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomMul x geomOne = x :=
  (realize_rcf5Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x

private lemma rcf_mul_assoc {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y z : M .num) :
    geomMul x (geomMul y z) = geomMul (geomMul x y) z :=
  (realize_rcf6Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y z

private lemma rcf_mul_comm {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y : M .num) : geomMul x y = geomMul y x :=
  (realize_rcf7Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y

private lemma rcf_exists_inv {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) :
    ∃ y : M .num, x ≠ geomZero → geomMul x y = geomOne :=
  (realize_rcf8Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x

private lemma rcf_mul_add {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y z : M .num) :
    geomMul x (geomAdd y z) = geomAdd (geomMul x y) (geomMul x z) :=
  (realize_rcf9Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y z

private lemma rcf_one_ne_zero {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : geomOne (M := M) ≠ geomZero :=
  realize_rcf10Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))

private lemma rcf_lt_irrefl {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : ¬ geomLt x x :=
  (realize_rcf11Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x

private lemma rcf_lt_asymm {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} : geomLt x y → ¬ geomLt y x :=
  (realize_rcf12Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y

private lemma rcf_lt_trans {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y z : M .num} (hxy : geomLt x y) (hyz : geomLt y z) :
    geomLt x z :=
  (realize_rcf13Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y z
    ⟨hxy, hyz⟩

private lemma rcf_lt_trichotomy {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y : M .num) : geomLt x y ∨ geomLt y x ∨ x = y :=
  (realize_rcf14Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y

private lemma rcf_add_lt_add_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) {y z : M .num} (hyz : geomLt y z) :
    geomLt (geomAdd x y) (geomAdd x z) :=
  (realize_rcf15Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y z hyz

private lemma rcf_mul_pos {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} (hx : geomLt geomZero x) (hy : geomLt geomZero y) :
    geomLt geomZero (geomMul x y) :=
  (realize_rcf16Sentence.mp ((models_edTheory_iff.mp hM).1 _ (rcf_mem_left (by simp)))) x y
    ⟨hx, hy⟩

private lemma rcf_add_zero {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomAdd x geomZero = x := by
  rw [rcf_add_comm hM, rcf_zero_add hM]

private lemma rcf_add_left_cancel {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y z : M .num} (h : geomAdd x y = geomAdd x z) : y = z := by
  obtain ⟨w, hw⟩ := rcf_exists_neg hM x
  have hwx : geomAdd w x = geomZero := by rw [rcf_add_comm hM, hw]
  calc y = geomAdd geomZero y := (rcf_zero_add hM y).symm
    _ = geomAdd (geomAdd w x) y := by rw [hwx]
    _ = geomAdd w (geomAdd x y) := (rcf_add_assoc hM w x y).symm
    _ = geomAdd w (geomAdd x z) := by rw [h]
    _ = geomAdd (geomAdd w x) z := rcf_add_assoc hM w x z
    _ = geomAdd geomZero z := by rw [hwx]
    _ = z := rcf_zero_add hM z

private lemma rcf_add_eq_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} (h : geomAdd x y = x) : y = geomZero := by
  apply rcf_add_left_cancel hM (x := x)
  rw [h, rcf_add_zero hM]

private lemma rcf_one_mul {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomMul geomOne x = x := by
  rw [rcf_mul_comm hM, rcf_mul_one hM]

private lemma rcf_mul_zero {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomMul x geomZero = geomZero := by
  have h : geomAdd (geomMul x geomZero) (geomMul x geomZero) = geomMul x geomZero := by
    rw [← rcf_mul_add hM, rcf_zero_add hM]
  exact rcf_add_eq_left hM h

private lemma rcf_zero_mul {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomMul geomZero x = geomZero := by
  rw [rcf_mul_comm hM, rcf_mul_zero hM]

private lemma rcf_add_mul {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x y z : M .num) :
    geomMul (geomAdd x y) z = geomAdd (geomMul x z) (geomMul y z) := by
  rw [rcf_mul_comm hM, rcf_mul_add hM, rcf_mul_comm hM z x, rcf_mul_comm hM z y]

private lemma rcf_mul_left_cancel {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y z : M .num} (hx : x ≠ geomZero)
    (h : geomMul x y = geomMul x z) : y = z := by
  obtain ⟨w, hw⟩ := rcf_exists_inv hM x
  have hwx : geomMul w x = geomOne := by rw [rcf_mul_comm hM, hw hx]
  calc y = geomMul geomOne y := (rcf_one_mul hM y).symm
    _ = geomMul (geomMul w x) y := by rw [hwx]
    _ = geomMul w (geomMul x y) := (rcf_mul_assoc hM w x y).symm
    _ = geomMul w (geomMul x z) := by rw [h]
    _ = geomMul (geomMul w x) z := rcf_mul_assoc hM w x z
    _ = geomMul geomOne z := by rw [hwx]
    _ = z := rcf_one_mul hM z

private lemma rcf_mul_eq_zero {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} (h : geomMul x y = geomZero) :
    x = geomZero ∨ y = geomZero := by
  by_cases hx : x = geomZero
  · exact Or.inl hx
  · right
    apply rcf_mul_left_cancel hM hx
    rw [h, rcf_mul_zero hM]

private lemma rcf_zero_lt_one {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : geomLt geomZero (geomOne (M := M)) := by
  rcases rcf_lt_trichotomy hM geomZero geomOne with h | h | h
  · exact h
  · obtain ⟨w, hw⟩ := rcf_exists_neg hM geomOne
    have hlt : geomLt geomZero w := by
      have h1 := rcf_add_lt_add_left hM w h
      rwa [rcf_add_comm hM w geomOne, hw, rcf_add_zero hM] at h1
    have hsq_pos : geomLt geomZero (geomMul w w) := rcf_mul_pos hM hlt hlt
    have hsq_eq : geomMul w w = geomOne := by
      apply rcf_add_left_cancel hM (x := w)
      calc geomAdd w (geomMul w w)
          = geomAdd (geomMul w geomOne) (geomMul w w) := by rw [rcf_mul_one hM]
        _ = geomMul w (geomAdd geomOne w) := (rcf_mul_add hM _ _ _).symm
        _ = geomZero := by rw [hw, rcf_mul_zero hM]
        _ = geomAdd w geomOne := by rw [rcf_add_comm hM, hw]
    rw [hsq_eq] at hsq_pos
    exact absurd hsq_pos (rcf_lt_asymm hM h)
  · exact absurd h.symm (rcf_one_ne_zero hM)

private lemma rcf_geomNat_two_ne_zero {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : geomNat (M := M) 2 ≠ geomZero := by
  have h01 : geomLt geomZero (geomOne (M := M)) := rcf_zero_lt_one hM
  have h12 : geomLt geomOne (geomAdd geomOne (geomOne (M := M))) := by
    have h := rcf_add_lt_add_left hM geomOne h01
    rwa [rcf_add_zero hM] at h
  have h02 : geomLt geomZero (geomNat (M := M) 2) := rcf_lt_trans hM h01 h12
  intro heq
  rw [heq] at h02
  exact rcf_lt_irrefl hM geomZero h02

private lemma rcf_double_eq_two_mul {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) : geomAdd x x = geomMul (geomNat (M := M) 2) x := by
  calc geomAdd x x
      = geomAdd (geomMul geomOne x) (geomMul geomOne x) := by rw [rcf_one_mul hM]
    _ = geomMul (geomAdd geomOne geomOne) x := (rcf_add_mul hM _ _ _).symm
    _ = geomMul (geomNat (M := M) 2) x := rfl

private lemma rcf_double_eq_zero {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x : M .num} (h : geomAdd x x = geomZero) : x = geomZero := by
  rw [rcf_double_eq_two_mul hM] at h
  exact (rcf_mul_eq_zero hM h).resolve_left (rcf_geomNat_two_ne_zero hM)

private lemma rcf_double_cancel {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} (h : geomAdd x x = geomAdd y y) : x = y := by
  rw [rcf_double_eq_two_mul hM, rcf_double_eq_two_mul hM] at h
  exact rcf_mul_left_cancel hM (rcf_geomNat_two_ne_zero hM) h

private lemma rcf_lt_of_le_of_ne {M : GeomSort → Type*} [edLang.MSStructure M]
    {x y : M .num} (hxy : geomLe x y) (hne : x ≠ y) : geomLt x y :=
  ((geomLe_iff x y).mp hxy).resolve_right hne

private lemma rcf_le_antisymm {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} (hxy : geomLe x y) (hyx : geomLe y x) : x = y := by
  by_contra hne
  exact rcf_lt_asymm hM (rcf_lt_of_le_of_ne hxy hne) (rcf_lt_of_le_of_ne hyx (Ne.symm hne))

private lemma rcf_lt_of_lt_of_le {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y z : M .num} (hxy : geomLt x y) (hyz : geomLe y z) :
    geomLt x z := by
  rcases (geomLe_iff y z).mp hyz with hyz_lt | rfl
  · exact rcf_lt_trans hM hxy hyz_lt
  · exact hxy

private lemma rcf_add_le_add_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) {y z : M .num} (hyz : geomLe y z) :
    geomLe (geomAdd x y) (geomAdd x z) := by
  rcases (geomLe_iff y z).mp hyz with hlt | rfl
  · exact Or.inl (rcf_add_lt_add_left hM x hlt)
  · exact Or.inr rfl

private lemma rcf_le_of_add_le_add_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (x : M .num) {y z : M .num}
    (h : geomLe (geomAdd x y) (geomAdd x z)) : geomLe y z := by
  obtain ⟨w, hw⟩ := rcf_exists_neg hM x
  have hwx : geomAdd w x = geomZero := by rw [rcf_add_comm hM, hw]
  have h1 := rcf_add_le_add_left hM w h
  rwa [rcf_add_assoc hM, rcf_add_assoc hM, hwx, rcf_zero_add hM, rcf_zero_add hM] at h1

private lemma rcf_exists_add_of_le {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x z : M .num} (hxz : geomLe x z) :
    ∃ y : M .num, geomLe geomZero y ∧ geomAdd x y = z := by
  obtain ⟨w, hw⟩ := rcf_exists_neg hM x
  refine ⟨geomAdd z w, ?_, ?_⟩
  · have h1 := rcf_add_le_add_left hM w hxz
    rwa [rcf_add_comm hM w x, hw, rcf_add_comm hM w z] at h1
  · rw [rcf_add_comm hM z w, rcf_add_assoc hM, hw, rcf_zero_add hM]

private lemma rcf_add_eq_zero_of_nonneg {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y : M .num} (hx : geomLe geomZero x) (hy : geomLe geomZero y)
    (hxy : geomAdd x y = geomZero) : x = geomZero := by
  have hx0 : geomLe x geomZero := by
    have h1 := rcf_add_le_add_left hM x hy
    rwa [rcf_add_zero hM, hxy] at h1
  exact rcf_le_antisymm hM hx0 hx

private lemma rcf_mul_lt_mul_of_pos_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y z : M .num} (hx : geomLt geomZero x) (hyz : geomLt y z) :
    geomLt (geomMul x y) (geomMul x z) := by
  obtain ⟨w, hw⟩ := rcf_exists_neg hM y
  have hpos : geomLt geomZero (geomAdd z w) := by
    have h1 := rcf_add_lt_add_left hM w hyz
    rwa [rcf_add_comm hM w y, hw, rcf_add_comm hM w z] at h1
  have hmul : geomLt geomZero (geomMul x (geomAdd z w)) := rcf_mul_pos hM hx hpos
  have h2 := rcf_add_lt_add_left hM (geomMul x y) hmul
  rw [rcf_add_zero hM, rcf_mul_add hM, rcf_add_comm hM (geomMul x z) (geomMul x w),
    rcf_add_assoc hM, ← rcf_mul_add hM, hw, rcf_mul_zero hM, rcf_zero_add hM] at h2
  exact h2

private lemma rcf_mul_le_mul_of_nonneg_right {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x y z : M .num} (hxy : geomLe x y) (hz : geomLe geomZero z) :
    geomLe (geomMul x z) (geomMul y z) := by
  rcases (geomLe_iff x y).mp hxy with hx_lt | rfl
  · rcases (geomLe_iff geomZero z).mp hz with hz_pos | hzero
    · rw [rcf_mul_comm hM x z, rcf_mul_comm hM y z]
      exact Or.inl (rcf_mul_lt_mul_of_pos_left hM hz_pos hx_lt)
    · rw [← hzero, rcf_mul_zero hM, rcf_mul_zero hM]
      exact Or.inr rfl
  · exact Or.inr rfl

end RcfHelpers

section GeometricHelpers

private lemma ed_d1 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a b : M .point) : geomLe geomZero (geomDist a b) :=
  realize_d1Sentence.mp (models_edTheory_iff.mp hM).2.1 a b

private lemma ed_d2 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a b : M .point) : geomDist a b = geomZero ↔ a = b :=
  realize_d2Sentence.mp (models_edTheory_iff.mp hM).2.2.1 a b

private lemma ed_d2_self {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a : M .point) : geomDist a a = geomZero :=
  (ed_d2 hM a a).mpr rfl

private lemma ed_d3 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a b : M .point) : geomDist a b = geomDist b a :=
  realize_d3Sentence.mp (models_edTheory_iff.mp hM).2.2.2.1 a b

private lemma ed_d4 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a b : M .point) {x : M .num} (hx : geomLe geomZero x) :
    ∃ c : M .point, geomBetween a b c ∧ geomDist b c = x :=
  realize_d4Sentence.mp (models_edTheory_iff.mp hM).2.2.2.2.1 a b x hx

private lemma ed_d5 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {a b c b' c' : M .point}
    (h1 : geomBetween a b' b) (h2 : geomBetween a c' c)
    (h3 : geomMul (geomDist a b') (geomDist a c) = geomMul (geomDist a c') (geomDist a b)) :
    geomMul (geomDist a b') (geomDist b c) = geomMul (geomDist b' c') (geomDist a b) :=
  realize_d5Sentence.mp (models_edTheory_iff.mp hM).2.2.2.2.2.1 a b c b' c' ⟨h1, h2, h3⟩

private lemma ed_d6 {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) :
    ∃ p₀ p₁ p₂ : M .point,
      geomDist p₀ p₁ ≠ geomZero ∧ geomDist p₀ p₁ = geomDist p₀ p₂ ∧
        geomDist p₀ p₁ = geomDist p₁ p₂ :=
  realize_d6Sentence.mp (models_edTheory_iff.mp hM).2.2.2.2.2.2.1

private lemma ed_between_symm {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {a b c : M .point} (h : geomBetween a b c) :
    geomBetween c b a := by
  rw [geomBetween_iff] at h ⊢
  rw [ed_d3 hM c a, h, rcf_add_comm hM, ed_d3 hM b a, ed_d3 hM c b]

private lemma ed_between_self_right {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a b : M .point) : geomBetween a b b := by
  rw [geomBetween_iff, ed_d2_self hM, rcf_add_zero hM]

private lemma ed_between_self_left {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (a b : M .point) : geomBetween a a b := by
  rw [geomBetween_iff, ed_d2_self hM, rcf_zero_add hM]

private lemma ed_triCong_symm {M : GeomSort → Type*} [edLang.MSStructure M]
    {a b c a' b' c' : M .point} (h : geomTriCong a b c a' b' c') :
    geomTriCong a' b' c' a b c :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

private lemma ed_triCong_cycle {M : GeomSort → Type*} [edLang.MSStructure M]
    {a b c a' b' c' : M .point} (h : geomTriCong a b c a' b' c') :
    geomTriCong b c a b' c' a' :=
  ⟨h.2.1, h.2.2, h.1⟩

private lemma ed_angleCong_of_triCong {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {p v q p' v' q' : M .point} (h : geomTriCong p' v' q' p v q) :
    geomAngleCong p v q p' v' q' :=
  ⟨p', q', h, Or.inl (ed_between_self_right hM v' p'), Or.inl (ed_between_self_right hM v' q')⟩

end GeometricHelpers

section SoundTheorems

/-- `Axiom D6'` follows from `Axiom D6` and the ordered-field and metric axioms of `edTheory`. -/
theorem edTheory_models_d6Prime {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : M ⊨ d6PrimeSentence := by
  rw [realize_d6PrimeSentence]
  obtain ⟨p₀, p₁, p₂, hne, h02, h12⟩ := ed_d6 hM
  have hlt : geomLt geomZero (geomDist p₀ p₁) :=
    rcf_lt_of_le_of_ne (ed_d1 hM p₀ p₁) hne.symm
  have hsum : geomLt (geomDist p₀ p₁) (geomAdd (geomDist p₀ p₁) (geomDist p₀ p₁)) := by
    have h := rcf_add_lt_add_left hM (geomDist p₀ p₁) hlt
    rwa [rcf_add_zero hM] at h
  have h20 : geomDist p₂ p₀ = geomDist p₀ p₁ := by rw [ed_d3 hM, h02]
  refine ⟨p₀, p₁, p₂, ?_, ?_, ?_⟩
  · rw [← h12, h20]; exact hsum
  · rw [← h12, h20]; exact hsum
  · rw [h20, ← h12]; exact hsum

/-- Points at equal distance from `b` on the open-endpoint ray from `a` through `b` coincide. -/
theorem edTheory_ray_uniqueness {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {a b c c' : M .point} (hab : a ≠ b)
    (hc : geomBetween a b c) (hc' : geomBetween a b c')
    (hd : geomDist b c = geomDist b c') : c = c' := by
  have hac : geomDist a c' = geomDist a c := by
    rw [geomBetween_iff] at hc hc'
    rw [hc', hc, hd]
  have hd5 := ed_d5 hM (a := a) (b := c) (c := c') (b' := b) (c' := b) hc hc' (by rw [hac])
  rw [ed_d2_self hM, rcf_zero_mul hM] at hd5
  have hab_ne : geomDist a b ≠ geomZero := fun h ↦ hab ((ed_d2 hM a b).mp h)
  have hcc' : geomDist c c' = geomZero := (rcf_mul_eq_zero hM hd5).resolve_left hab_ne
  exact (ed_d2 hM c c').mp hcc'

/-- Points at equal distance from `a` on segment `a b` (`a ≠ b`) coincide. -/
theorem edTheory_segment_point_uniqueness {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {a b' c' b : M .point} (hab : a ≠ b)
    (hb' : geomBetween a b' b) (hc' : geomBetween a c' b)
    (hd : geomDist a b' = geomDist a c') : b' = c' := by
  have hd5 := ed_d5 hM (a := a) (b := b) (c := b) (b' := b') (c' := c') hb' hc' (by rw [hd])
  rw [ed_d2_self hM, rcf_mul_zero hM] at hd5
  have hab_ne : geomDist a b ≠ geomZero := fun h ↦ hab ((ed_d2 hM a b).mp h)
  have hbc : geomDist b' c' = geomZero :=
    (rcf_mul_eq_zero hM hd5.symm).resolve_right hab_ne
  exact (ed_d2 hM b' c').mp hbc

/-- Theorem 1 (`SSS → AAA`): congruent triangles have all three pairs of corresponding angles
congruent. -/
theorem edTheory_models_thm1SssAaa {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : M ⊨ thm1SssAaaSentence := by
  rw [realize_thm1SssAaaSentence]
  intro a b c a' b' c' htri
  refine ⟨ed_angleCong_of_triCong hM (ed_triCong_symm htri),
    ed_angleCong_of_triCong hM (ed_triCong_cycle (ed_triCong_symm htri)),
    ed_angleCong_of_triCong hM (ed_triCong_cycle (ed_triCong_cycle (ed_triCong_symm htri)))⟩

/-- Theorem 2 (`SAS`): two triangles with two pairs of sides and the included angle congruent are
congruent. -/
theorem edTheory_models_thm2Sas {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : M ⊨ thm2SasSentence := by
  rw [realize_thm2SasSentence]
  rintro a b c a' b' c' ⟨hab, hac, s, t, htri, hs, ht⟩
  have hsa' : geomDist a' s = geomDist a' b' := by
    rw [ed_d3 hM a' s, htri.1, ed_d3 hM b a, hab]
  have hs_eq : s = b' := by
    rcases hs with hs | hs
    · rw [geomBetween_iff, hsa'] at hs
      exact (ed_d2 hM s b').mp (rcf_add_eq_left hM hs.symm)
    · rw [geomBetween_iff, hsa'] at hs
      exact ((ed_d2 hM b' s).mp (rcf_add_eq_left hM hs.symm)).symm
  have hta' : geomDist a' t = geomDist a' c' := by
    rw [htri.2.1, hac]
  have ht_eq : t = c' := by
    rcases ht with ht | ht
    · rw [geomBetween_iff, hta'] at ht
      exact (ed_d2 hM t c').mp (rcf_add_eq_left hM ht.symm)
    · rw [geomBetween_iff, hta'] at ht
      exact ((ed_d2 hM c' t).mp (rcf_add_eq_left hM ht.symm)).symm
  subst hs_eq ht_eq
  exact ed_triCong_symm htri

/-- Corollary 1: the base angles of an isosceles triangle are congruent. -/
theorem edTheory_models_cor1Isosceles {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : M ⊨ cor1IsoscelesSentence := by
  rw [realize_cor1IsoscelesSentence]
  intro a b c hca
  refine ed_angleCong_of_triCong hM ⟨hca.symm, ed_d3 hM b a, ?_⟩
  rw [ed_d3 hM a c, hca, ed_d3 hM c b]

/-- Doubling the sides of an angle preserves angle congruence in any model of `edTheory`,
including when `v = x`. -/
theorem geomAngleCong_double {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {x v y x' v' y' : M .point}
    (h1 : geomDist v' x' = geomAdd (geomDist v x) (geomDist v x))
    (h2 : geomDist v' y' = geomAdd (geomDist v y) (geomDist v y))
    (h3 : geomDist x' y' = geomAdd (geomDist x y) (geomDist x y)) :
    geomAngleCong x' v' y' x v y := by
  obtain ⟨p'', hbp, hdp⟩ := ed_d4 hM v x (ed_d1 hM v x)
  obtain ⟨q'', hbq, hdq⟩ := ed_d4 hM v y (ed_d1 hM v y)
  have hvp : geomDist v p'' = geomDist v' x' := by
    rw [geomBetween_iff] at hbp
    rw [hbp, hdp, h1]
  have hvq : geomDist v q'' = geomDist v' y' := by
    rw [geomBetween_iff] at hbq
    rw [hbq, hdq, h2]
  have hpq : geomDist p'' q'' = geomDist x' y' := by
    by_cases hvx : v = x
    · have hvx0 : geomDist v x = geomZero := (ed_d2 hM v x).mpr hvx
      have hpv0 : geomDist v p'' = geomZero := by
        rw [hvp, h1, hvx0, rcf_add_zero hM]
      have hpv : p'' = v := ((ed_d2 hM v p'').mp hpv0).symm
      rw [hpv, hvq, h2, hvx, ← h3]
    · have hmul_eq :
          geomMul (geomDist v x) (geomDist v q'') =
            geomMul (geomDist v y) (geomDist v p'') := by
        rw [hvq, h2, hvp, h1, rcf_mul_add hM, rcf_mul_add hM, rcf_mul_comm hM (geomDist v y)]
      have hd5 := ed_d5 hM hbp hbq hmul_eq
      have hd5' :
          geomMul (geomDist v x) (geomDist p'' q'') =
            geomMul (geomDist v x) (geomAdd (geomDist x y) (geomDist x y)) := by
        calc geomMul (geomDist v x) (geomDist p'' q'')
            = geomMul (geomDist x y) (geomDist v p'') := hd5
          _ = geomMul (geomDist x y) (geomAdd (geomDist v x) (geomDist v x)) := by
              rw [hvp, h1]
          _ = geomAdd (geomMul (geomDist x y) (geomDist v x))
                (geomMul (geomDist x y) (geomDist v x)) := rcf_mul_add hM _ _ _
          _ = geomAdd (geomMul (geomDist v x) (geomDist x y))
                (geomMul (geomDist v x) (geomDist x y)) := by
              rw [rcf_mul_comm hM (geomDist x y)]
          _ = geomMul (geomDist v x) (geomAdd (geomDist x y) (geomDist x y)) :=
              (rcf_mul_add hM _ _ _).symm
      have hvx_ne : geomDist v x ≠ geomZero := fun h ↦ hvx ((ed_d2 hM v x).mp h)
      rw [rcf_mul_left_cancel hM hvx_ne hd5', h3]
  refine ⟨p'', q'', ⟨?_, ?_, ?_⟩, Or.inr hbp, Or.inr hbq⟩
  · rw [ed_d3 hM p'' v, hvp, ed_d3 hM v' x']
  · exact hvq
  · rw [ed_d3 hM q'' p'', hpq, ed_d3 hM y' x']

private lemma midpoint_segment_eq {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) {o x₁ m₁ x₂ m₂ : M .point} {s : M .num}
    (hb1 : geomBetween o m₁ x₁) (hb2 : geomBetween o m₂ x₂)
    (hd1 : geomDist o x₁ = geomAdd (geomDist o m₁) (geomDist o m₁))
    (hd2 : geomDist o x₂ = geomAdd (geomDist o m₂) (geomDist o m₂))
    (hs : geomDist x₁ x₂ = geomAdd s s) :
    geomDist m₁ m₂ = s := by
  by_cases hox : o = x₁
  · have h0 : geomDist o x₁ = geomZero := (ed_d2 hM o x₁).mpr hox
    rw [h0] at hd1
    have hm10 : geomDist o m₁ = geomZero := rcf_double_eq_zero hM hd1.symm
    have hm1 : m₁ = o := ((ed_d2 hM o m₁).mp hm10).symm
    rw [hm1]
    have h2 : geomAdd (geomDist o m₂) (geomDist o m₂) = geomAdd s s := by
      rw [← hd2, hox, hs]
    exact rcf_double_cancel hM h2
  · have hm1_ne : geomDist o m₁ ≠ geomZero := by
      intro h0
      rw [h0, rcf_add_zero hM] at hd1
      exact hox ((ed_d2 hM o x₁).mp hd1)
    have hmul_eq :
        geomMul (geomDist o m₁) (geomDist o x₂) =
          geomMul (geomDist o m₂) (geomDist o x₁) := by
      rw [hd2, hd1, rcf_mul_add hM, rcf_mul_add hM, rcf_mul_comm hM (geomDist o m₂)]
    have hd5 := ed_d5 hM hb1 hb2 hmul_eq
    have hprod :
        geomAdd (geomMul (geomDist o m₁) s) (geomMul (geomDist o m₁) s) =
          geomAdd (geomMul (geomDist o m₁) (geomDist m₁ m₂))
            (geomMul (geomDist o m₁) (geomDist m₁ m₂)) := by
      calc geomAdd (geomMul (geomDist o m₁) s) (geomMul (geomDist o m₁) s)
          = geomMul (geomDist o m₁) (geomAdd s s) := (rcf_mul_add hM _ _ _).symm
        _ = geomMul (geomDist o m₁) (geomDist x₁ x₂) := by rw [hs]
        _ = geomMul (geomDist m₁ m₂) (geomDist o x₁) := hd5
        _ = geomMul (geomDist m₁ m₂) (geomAdd (geomDist o m₁) (geomDist o m₁)) := by rw [hd1]
        _ = geomAdd (geomMul (geomDist m₁ m₂) (geomDist o m₁))
              (geomMul (geomDist m₁ m₂) (geomDist o m₁)) := rcf_mul_add hM _ _ _
        _ = geomAdd (geomMul (geomDist o m₁) (geomDist m₁ m₂))
              (geomMul (geomDist o m₁) (geomDist m₁ m₂)) := by
            rw [rcf_mul_comm hM (geomDist m₁ m₂)]
    exact (rcf_mul_left_cancel hM hm1_ne (rcf_double_cancel hM hprod)).symm

/-- Theorem 6 (Interior angle sum): the three interior angles of any triangle copy into the three
adjacent angles formed at the midpoint of one side via the midpoints of the other two sides. -/
theorem edTheory_models_thm6InteriorAngleSum {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) : M ⊨ thm6InteriorAngleSumSentence := by
  rw [realize_thm6InteriorAngleSumSentence]
  rintro a b c p q v ⟨hb_apb, hb_bvc, hb_aqc, hd_p, hd_v, hd_q⟩
  have hab_ap : geomDist a b = geomAdd (geomDist a p) (geomDist a p) := by
    rw [(geomBetween_iff a p b).mp hb_apb, hd_p]
  have hab_pb : geomDist a b = geomAdd (geomDist p b) (geomDist p b) := by
    rw [hab_ap, hd_p]
  have hba_bp : geomDist b a = geomAdd (geomDist b p) (geomDist b p) := by
    rw [ed_d3 hM b a, hab_pb, ed_d3 hM p b]
  have hbc_bv : geomDist b c = geomAdd (geomDist b v) (geomDist b v) := by
    rw [(geomBetween_iff b v c).mp hb_bvc, hd_v]
  have hcb_cv : geomDist c b = geomAdd (geomDist c v) (geomDist c v) := by
    rw [ed_d3 hM c b, hbc_bv, hd_v, ed_d3 hM v c]
  have hac_aq : geomDist a c = geomAdd (geomDist a q) (geomDist a q) := by
    rw [(geomBetween_iff a q c).mp hb_aqc, hd_q]
  have hac_qc : geomDist a c = geomAdd (geomDist q c) (geomDist q c) := by
    rw [hac_aq, hd_q]
  have hca_cq : geomDist c a = geomAdd (geomDist c q) (geomDist c q) := by
    rw [ed_d3 hM c a, hac_qc, ed_d3 hM q c]
  have hpv : geomDist p v = geomDist q c :=
    midpoint_segment_eq hM (ed_between_symm hM hb_apb) hb_bvc hba_bp hbc_bv hac_qc
  have hqv : geomDist q v = geomDist p b :=
    midpoint_segment_eq hM (ed_between_symm hM hb_aqc) (ed_between_symm hM hb_bvc)
      hca_cq hcb_cv hab_pb
  have hpq : geomDist p q = geomDist b v :=
    midpoint_segment_eq hM hb_apb hb_aqc hab_ap hac_aq hbc_bv
  refine ⟨?_, ?_, ?_⟩
  · refine geomAngleCong_double hM ?_ ?_ hca_cq
    · rw [hbc_bv, hd_v]
    · rw [hba_bp, ed_d3 hM b p, ← hqv, ed_d3 hM q v]
  · refine geomAngleCong_double hM ?_ ?_ ?_
    · rw [hab_pb, ← hqv, ed_d3 hM q v]
    · rw [hac_qc, ← hpv, ed_d3 hM p v]
    · rw [hbc_bv, ← hpq, ed_d3 hM p q]
  · refine geomAngleCong_double hM ?_ ?_ hab_pb
    · rw [hca_cq, ed_d3 hM c q, ← hpv, ed_d3 hM p v]
    · rw [hcb_cv, ed_d3 hM c v, ← hd_v, ed_d3 hM b v]

/-- Under `edTheory` and the triangle inequality (Theorem 8), every length `0 ≤ r ≤ d(a, b)`
is realized by an interior point `u` on segment `a b`. -/
theorem edTheory_interior_segment_of_triangleIneq {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (h8 : M ⊨ thm8TriangleInequalitySentence)
    {a b : M .point} {r : M .num} (hr0 : geomLe geomZero r) (hrd : geomLe r (geomDist a b)) :
    ∃ u : M .point, geomBetween a u b ∧ geomDist a u = r := by
  by_cases hab : a = b
  · subst hab
    rw [ed_d2_self hM] at hrd
    have hr : r = geomZero := rcf_le_antisymm hM hrd hr0
    exact ⟨a, ed_between_self_right hM a a, by rw [ed_d2_self hM, hr]⟩
  · have htri := realize_thm8TriangleInequalitySentence.mp h8
    obtain ⟨p, hbp, hdp⟩ := ed_d4 hM b a (x := geomOne) (Or.inl (rcf_zero_lt_one hM))
    have hb_pab : geomBetween p a b := ed_between_symm hM hbp
    have hpa : geomDist p a = geomOne := by rw [ed_d3 hM, hdp]
    have hpa_ne : p ≠ a := by
      intro h
      rw [h, ed_d2_self hM] at hpa
      exact rcf_one_ne_zero hM hpa.symm
    obtain ⟨u, hb_pau, hdu⟩ := ed_d4 hM p a hr0
    have hpu : geomDist p u = geomAdd geomOne r := by
      rw [geomBetween_iff] at hb_pau
      rw [hb_pau, hpa, hdu]
    obtain ⟨y, hy0, hry⟩ := rcf_exists_add_of_le hM hrd
    obtain ⟨b₁, hb_pub1, hdb1⟩ := ed_d4 hM p u hy0
    have hpb1 : geomDist p b₁ = geomAdd geomOne (geomDist a b) := by
      rw [geomBetween_iff] at hb_pub1
      rw [hb_pub1, hpu, hdb1, ← rcf_add_assoc hM, hry]
    have hle1 : geomLe (geomDist a b₁) (geomDist a b) := by
      have h := htri a b₁ u
      rwa [hdu, ed_d3 hM b₁ u, hdb1, hry] at h
    have hle2 : geomLe (geomDist a b) (geomDist a b₁) := by
      have h := htri p b₁ a
      rw [hpb1, hpa, ed_d3 hM b₁ a] at h
      exact rcf_le_of_add_le_add_left hM geomOne h
    have hd_ab1 : geomDist a b₁ = geomDist a b := rcf_le_antisymm hM hle1 hle2
    have hb_pab1 : geomBetween p a b₁ := by
      rw [geomBetween_iff, hpb1, hpa, hd_ab1]
    have hb1_eq : b₁ = b := edTheory_ray_uniqueness hM hpa_ne hb_pab1 hb_pab hd_ab1
    have hub : geomDist u b = y := by rw [← hb1_eq, hdb1]
    refine ⟨u, ?_, hdu⟩
    rw [geomBetween_iff, hdu, hub, hry]

private lemma thm4_first_angle_of_triangleIneq {M : GeomSort → Type*} [edLang.MSStructure M]
    (hM : M ⊨ edTheory) (h8 : M ⊨ thm8TriangleInequalitySentence)
    {a b c b' c' : M .point} (hab : a ≠ b)
    (hbb' : geomBetween a b' b) (hcc' : geomBetween a c' c)
    (hprop : geomMul (geomDist a b') (geomDist a c) = geomMul (geomDist a c') (geomDist a b)) :
    geomAngleCong a b' c' a b c := by
  have hab_ne : geomDist a b ≠ geomZero := fun h ↦ hab ((ed_d2 hM a b).mp h)
  by_cases hb'a : b' = a
  · have hc'a : c' = a := by
      rw [hb'a, ed_d2_self hM, rcf_zero_mul hM] at hprop
      have h0 : geomDist a c' = geomZero :=
        (rcf_mul_eq_zero hM hprop.symm).resolve_right hab_ne
      exact ((ed_d2 hM a c').mp h0).symm
    refine ⟨b, b, ⟨?_, ?_, ?_⟩, Or.inl (ed_between_self_left hM b a),
      Or.inl (ed_between_self_left hM b c)⟩
    · rw [hb'a, ed_d2_self hM, ed_d2_self hM]
    · rw [hb'a, hc'a, ed_d2_self hM, ed_d2_self hM]
    · rw [hc'a, ed_d2_self hM, ed_d2_self hM]
  · have hle_ab : geomLe (geomDist a b') (geomDist a b) := by
      rw [geomBetween_iff] at hbb'
      have h := rcf_add_le_add_left hM (geomDist a b') (ed_d1 hM b' b)
      rwa [rcf_add_zero hM, ← hbb'] at h
    have hd5 := ed_d5 hM hbb' hcc' hprop
    have hb'a_ne : geomDist a b' ≠ geomZero := fun h ↦ hb'a ((ed_d2 hM a b').mp h).symm
    have hb'a_pos : geomLt geomZero (geomDist a b') :=
      rcf_lt_of_le_of_ne (ed_d1 hM a b') hb'a_ne.symm
    have hle_bc : geomLe (geomDist b' c') (geomDist b c) := by
      rcases rcf_lt_trichotomy hM (geomDist b' c') (geomDist b c) with hlt | hgt | heq
      · exact Or.inl hlt
      · have h1 := rcf_mul_lt_mul_of_pos_left hM hb'a_pos hgt
        have h2 := rcf_mul_le_mul_of_nonneg_right hM hle_ab (ed_d1 hM b' c')
        have hlt_self := rcf_lt_of_lt_of_le hM h1 h2
        rw [hd5, rcf_mul_comm hM (geomDist a b) (geomDist b' c')] at hlt_self
        exact absurd hlt_self (rcf_lt_irrefl hM _)
      · exact Or.inr heq
    obtain ⟨u, hbu, hdu⟩ := edTheory_interior_segment_of_triangleIneq hM h8
      (ed_d1 hM a b') (by rw [ed_d3 hM b a]; exact hle_ab)
    obtain ⟨v, hbv, hdv⟩ := edTheory_interior_segment_of_triangleIneq hM h8
      (ed_d1 hM b' c') hle_bc
    have hmul_b : geomMul (geomDist b u) (geomDist b c) =
        geomMul (geomDist b v) (geomDist b a) := by
      rw [hdu, hdv, ed_d3 hM b a, hd5]
    have hd5_b := ed_d5 hM hbu hbv hmul_b
    have huv : geomDist u v = geomDist a c' := by
      have hprod : geomMul (geomDist a b) (geomDist u v) =
          geomMul (geomDist a b) (geomDist a c') := by
        calc geomMul (geomDist a b) (geomDist u v)
            = geomMul (geomDist u v) (geomDist b a) := by rw [ed_d3 hM b a, rcf_mul_comm hM]
          _ = geomMul (geomDist b u) (geomDist a c) := hd5_b.symm
          _ = geomMul (geomDist a b') (geomDist a c) := by rw [hdu]
          _ = geomMul (geomDist a c') (geomDist a b) := hprop
          _ = geomMul (geomDist a b) (geomDist a c') := rcf_mul_comm hM _ _
      exact rcf_mul_left_cancel hM hab_ne hprod
    refine ⟨u, v, ⟨?_, hdv, ?_⟩, Or.inl hbu, Or.inl hbv⟩
    · rw [ed_d3 hM u b, hdu]
    · rw [ed_d3 hM v u, huv, ed_d3 hM a c']

/-- Theorem 4 (similar triangles, `SSS → AAA`) holds in every model of `edTheory` that satisfies
Theorem 8 (the triangle inequality). -/
theorem edTheory_models_thm4SimSssAaa_of_triangleIneq {M : GeomSort → Type*}
    [edLang.MSStructure M] (hM : M ⊨ edTheory) (h8 : M ⊨ thm8TriangleInequalitySentence) :
    M ⊨ thm4SimSssAaaSentence := by
  rw [realize_thm4SimSssAaaSentence]
  rintro a b c b' c' ⟨hab, hbb', hcc', hprop⟩
  refine ⟨thm4_first_angle_of_triangleIneq hM h8 hab hbb' hcc' hprop, ?_⟩
  by_cases hac : a = c
  · subst hac
    have hc'a : c' = a := by
      rw [geomBetween_iff, ed_d2_self hM] at hcc'
      exact ((ed_d2 hM a c').mp (rcf_add_eq_zero_of_nonneg hM (ed_d1 hM a c')
        (ed_d1 hM c' a) hcc'.symm)).symm
    refine ⟨a, b', ⟨?_, ?_, rfl⟩, Or.inl (ed_between_self_right hM a a), Or.inl hbb'⟩
    · rw [hc'a]
    · rw [hc'a]
  · exact thm4_first_angle_of_triangleIneq hM h8 hac hcc' hbb' hprop.symm

end SoundTheorems

end Papers.arxiv_2511_08494
