module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.DiscreteExamples
public import Papers.arxiv_2503_14117.DiscreteExamples
public import Papers.arxiv_2503_14117.ZwickAndCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Transference of Lower Bounds Between Discrete Spaces

This module formalizes Section 2.4 (`sec:transference`) of Bruno P. Cavalar and
Igor C. Oliveira, *"Boolean Circuit Complexity and Two-Dimensional Cover Problems"*
(`arXiv:2503.14117`).

## Main definitions

* `Papers.arxiv_2503_14117.preimageFinset`, `GenStep.pullback`: pullback along maps `Γ₁ → Γ₂`.
* `Papers.arxiv_2503_14117.finTwoPowEquiv`, `binaryPairEquiv`, `graphBoolFn`: canonical
  binary encoding bijection `Fin (2^n) × Fin (2^n) ≃ Assignment (2*n)`.
* `Papers.arxiv_2503_14117.doubledGraphFn`: the `(2n + 1)`-bit Boolean function
  `F(b, z) = if b then f_H(z) else !f_H(z)` from Remark 14 (`rk:transf`).

## Main results

* Lemma 12 (`l:injective`): `injective_transference_discComp_multi`,
  `injective_transference_discComp`, and their `interComp` and `unionComp` counterparts.
* Lemma 13 (`l:graph_to_circuit`): `graph_to_circuit_interComp`.
* Remark 14 (`rk:transf`): `doubledGraphFn_boolSize_ge` and `doubledGraphFn_boolSize_ge_general`.
* Remark 15 (`main.tex:676`): `graph_from_circuit_discComp` and
  `exists_zero_interComp_high_circuit`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 3. Lemma 12 (`l:injective`): Injective Transference Lemma -/

/-- Pullback of a finset `S ⊆ Γ₂` along `φ : Γ₁ → Γ₂`. -/
def preimageFinset {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (S : Finset Γ₂) : Finset Γ₁ :=
  Finset.univ.filter fun x ↦ φ x ∈ S

/-- Membership characterization of `preimageFinset`. -/
@[simp] theorem mem_preimageFinset {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (S : Finset Γ₂) (x : Γ₁) :
    x ∈ preimageFinset φ S ↔ φ x ∈ S := by
  simp [preimageFinset]

/-- `preimageFinset` preserves unions. -/
@[simp] theorem preimageFinset_union {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (S T : Finset Γ₂) :
    preimageFinset φ (S ∪ T) = preimageFinset φ S ∪ preimageFinset φ T := by
  ext x; simp

/-- `preimageFinset` preserves intersections. -/
@[simp] theorem preimageFinset_inter {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (S T : Finset Γ₂) :
    preimageFinset φ (S ∩ T) = preimageFinset φ S ∩ preimageFinset φ T := by
  ext x; simp

/-- For an injective map `φ`, `φ⁻¹(φ(A)) = A`. -/
@[simp] theorem preimageFinset_image {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ) (A : Finset Γ₁) :
    preimageFinset φ (A.image φ) = A := by
  ext x
  simp only [mem_preimageFinset, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hφ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Pullback of a single generation step along `φ : Γ₁ → Γ₂`. -/
def GenStep.pullback {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (s : GenStep Γ₂) : GenStep Γ₁ :=
  ⟨s.op, preimageFinset φ s.lhs, preimageFinset φ s.rhs⟩

/-- Evaluation of a pulled-back step equals the pullback of the evaluation. -/
@[simp] theorem GenStep.eval_pullback {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁]
    [DecidableEq Γ₂] (φ : Γ₁ → Γ₂) (s : GenStep Γ₂) :
    (s.pullback φ).eval = preimageFinset φ s.eval := by
  rcases s with ⟨op, l, r⟩
  cases op <;> simp [GenStep.pullback]

/-- Pulling back preserves `interCount`. -/
@[simp] theorem interCount_map_pullback {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (P : List (GenStep Γ₂)) :
    interCount (P.map (GenStep.pullback φ)) = interCount P := by
  induction P with
  | nil => simp
  | cons s rest ih => simp [GenStep.pullback, ih]

/-- Pulling back preserves `unionCount`. -/
@[simp] theorem unionCount_map_pullback {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (P : List (GenStep Γ₂)) :
    unionCount (P.map (GenStep.pullback φ)) = unionCount P := by
  induction P with
  | nil => simp
  | cons s rest ih => simp [GenStep.pullback, ih]

/-- Pulling back preserves validity relative to the pulled-back pool. -/
theorem validSteps_pullback {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    (φ : Γ₁ → Γ₂) (avail : Finset (Finset Γ₂)) {P : List (GenStep Γ₂)} (hv : ValidSteps avail P) :
    ValidSteps (avail.image (preimageFinset φ)) (P.map (GenStep.pullback φ)) := by
  induction P generalizing avail with
  | nil => simp
  | cons s rest ih =>
    rw [validSteps_cons] at hv
    rcases hv with ⟨hl, hr, hrest⟩
    rw [List.map_cons, validSteps_cons]
    refine ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hr, ?_⟩
    rw [GenStep.eval_pullback, ← Finset.image_insert]
    exact ih (insert s.eval avail) hrest

/-- Pulling back a generating sequence for `φ(A₁)` along injective `φ` generates `A₁`. -/
theorem generatesFrom_pullback {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ) {B₂ : Finset (Finset Γ₂)} {A₁ : Finset Γ₁}
    {P₂ : List (GenStep Γ₂)} (hP₂ : GeneratesFrom B₂ (A₁.image φ) P₂) :
    GeneratesFrom (B₂.image (preimageFinset φ)) A₁ (P₂.map (GenStep.pullback φ)) := by
  rcases (generatesFrom_iff _ _ _).mp hP₂ with ⟨hne, hv, hlast⟩
  have hne' : P₂.map (GenStep.pullback φ) ≠ [] := fun hnil ↦ hne (List.map_eq_nil_iff.mp hnil)
  rw [generatesFrom_iff]
  refine ⟨hne', validSteps_pullback φ B₂ hv, ?_⟩
  rw [List.getLast_map hne', GenStep.eval_pullback, hlast, preimageFinset_image hφ]

/-- Appending a sequence generating `T` after one generating `X` generates `insert X T`. -/
private theorem generatesAllFrom_insert_append {Γ : Type*} [DecidableEq Γ]
    {B T : Finset (Finset Γ)} {X : Finset Γ} {P₁ P₂ : List (GenStep Γ)}
    (hP₁ : GeneratesFrom B X P₁) (hP₂ : GeneratesAllFrom B T P₂) :
    GeneratesAllFrom B (insert X T) (P₁ ++ P₂) := by
  rcases (generatesFrom_iff B X P₁).mp hP₁ with ⟨hne₁, hv₁, hlast₁⟩
  rcases (generatesAllFrom_iff B T P₂).mp hP₂ with ⟨hv₂, hall₂⟩
  rw [generatesAllFrom_iff]
  refine ⟨(validSteps_append B P₁ P₂).mpr
    ⟨hv₁, validSteps_mono (subset_endPool B P₁) hv₂⟩, fun Y hY ↦ ?_⟩
  rcases Finset.mem_insert.mp hY with rfl | hYT
  · exact ⟨P₁.getLast hne₁, List.mem_append_left P₂ (List.getLast_mem hne₁), hlast₁⟩
  · obtain ⟨s, hs, hseval⟩ := hall₂ Y hYT
    exact ⟨s, List.mem_append_right P₁ hs, hseval⟩

/-- Simultaneous discrete complexity is bounded above by the sum of individual complexities. -/
theorem multiDiscComp_le_sum_discComp {Γ : Type*} [DecidableEq Γ]
    (T B : Finset (Finset Γ)) :
    multiDiscComp T B ≤ ∑ X ∈ T, discComp X B := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hgen : GeneratesAllFrom B ∅ ([] : List (GenStep Γ)) :=
      (generatesAllFrom_iff _ _ _).mpr ⟨by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    simpa using multiDiscComp_le hgen
  | insert X T hXT ih =>
    rw [Finset.sum_insert hXT]
    by_cases hX : discComp X B = ⊤
    · rw [hX, top_add]; exact le_top
    · by_cases hsum : ∑ Y ∈ T, discComp Y B = ⊤
      · rw [hsum, add_top]; exact le_top
      · have hTfin : multiDiscComp T B ≠ ⊤ := ne_top_of_le_ne_top hsum ih
        obtain ⟨P₁, hP₁, hlen₁⟩ :=
          exists_generatesFrom_length_eq_discComp (discComp_ne_top_iff.mp hX)
        obtain ⟨P₂, hP₂, hlen₂⟩ := exists_generatesAllFrom_length_eq_multiDiscComp hTfin
        calc multiDiscComp (insert X T) B
            ≤ ((P₁ ++ P₂).length : ℕ∞) := multiDiscComp_le (generatesAllFrom_insert_append hP₁ hP₂)
          _ = (P₁.length : ℕ∞) + (P₂.length : ℕ∞) := by simp [List.length_append]
          _ = discComp X B + multiDiscComp T B := by rw [hlen₁, hlen₂]
          _ ≤ discComp X B + ∑ Y ∈ T, discComp Y B := add_le_add_right ih _

/-- Simultaneous intersection complexity is bounded above by the sum of individual complexities. -/
theorem multiInterComp_le_sum_interComp {Γ : Type*} [DecidableEq Γ]
    (T B : Finset (Finset Γ)) :
    multiInterComp T B ≤ ∑ X ∈ T, interComp X B := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hgen : GeneratesAllFrom B ∅ ([] : List (GenStep Γ)) :=
      (generatesAllFrom_iff _ _ _).mpr ⟨by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    simpa using multiInterComp_le hgen
  | insert X T hXT ih =>
    rw [Finset.sum_insert hXT]
    by_cases hX : interComp X B = ⊤
    · rw [hX, top_add]; exact le_top
    · by_cases hsum : ∑ Y ∈ T, interComp Y B = ⊤
      · rw [hsum, add_top]; exact le_top
      · have hTfin : multiInterComp T B ≠ ⊤ := ne_top_of_le_ne_top hsum ih
        obtain ⟨P₁, hP₁, hcnt₁⟩ :=
          exists_generatesFrom_interCount_eq_interComp (interComp_ne_top_iff.mp hX)
        obtain ⟨P₂, hP₂, hcnt₂⟩ := exists_generatesAllFrom_interCount_eq_multiInterComp hTfin
        calc multiInterComp (insert X T) B
            ≤ (interCount (P₁ ++ P₂) : ℕ∞) :=
              multiInterComp_le (generatesAllFrom_insert_append hP₁ hP₂)
          _ = (interCount P₁ : ℕ∞) + (interCount P₂ : ℕ∞) := by simp
          _ = interComp X B + multiInterComp T B := by rw [hcnt₁, hcnt₂]
          _ ≤ interComp X B + ∑ Y ∈ T, interComp Y B := add_le_add_right ih _

/-- Simultaneous union complexity is bounded above by the sum of individual complexities. -/
theorem multiUnionComp_le_sum_unionComp {Γ : Type*} [DecidableEq Γ]
    (T B : Finset (Finset Γ)) :
    multiUnionComp T B ≤ ∑ X ∈ T, unionComp X B := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hgen : GeneratesAllFrom B ∅ ([] : List (GenStep Γ)) :=
      (generatesAllFrom_iff _ _ _).mpr ⟨by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    simpa using multiUnionComp_le hgen
  | insert X T hXT ih =>
    rw [Finset.sum_insert hXT]
    by_cases hX : unionComp X B = ⊤
    · rw [hX, top_add]; exact le_top
    · by_cases hsum : ∑ Y ∈ T, unionComp Y B = ⊤
      · rw [hsum, add_top]; exact le_top
      · have hTfin : multiUnionComp T B ≠ ⊤ := ne_top_of_le_ne_top hsum ih
        obtain ⟨P₁, hP₁, hcnt₁⟩ :=
          exists_generatesFrom_unionCount_eq_unionComp (unionComp_ne_top_iff.mp hX)
        obtain ⟨P₂, hP₂, hcnt₂⟩ := exists_generatesAllFrom_unionCount_eq_multiUnionComp hTfin
        calc multiUnionComp (insert X T) B
            ≤ (unionCount (P₁ ++ P₂) : ℕ∞) :=
              multiUnionComp_le (generatesAllFrom_insert_append hP₁ hP₂)
          _ = (unionCount P₁ : ℕ∞) + (unionCount P₂ : ℕ∞) := by simp
          _ = unionComp X B + multiUnionComp T B := by rw [hcnt₁, hcnt₂]
          _ ≤ unionComp X B + ∑ Y ∈ T, unionComp Y B := add_le_add_right ih _

/-- Composing a generator of all pullbacks of `B₂` with a pulled-back generator for `φ(A₁)`. -/
private theorem generatesFrom_pullback_compose
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    {A₁ : Finset Γ₁} {B₁ : Finset (Finset Γ₁)} {B₂ : Finset (Finset Γ₂)}
    {P₂ : List (GenStep Γ₂)} {Q : List (GenStep Γ₁)}
    (hP₂ : GeneratesFrom B₂ (A₁.image φ) P₂)
    (hQ : GeneratesAllFrom B₁ (B₂.image (preimageFinset φ)) Q) :
    GeneratesFrom B₁ A₁ (Q ++ P₂.map (GenStep.pullback φ)) := by
  rcases (generatesFrom_iff _ _ _).mp (generatesFrom_pullback hφ hP₂) with ⟨hne', hv', hlast'⟩
  rcases (generatesAllFrom_iff _ _ _).mp hQ with ⟨hvQ, hallQ⟩
  have hsubQ : B₂.image (preimageFinset φ) ⊆ endPool B₁ Q := fun X hX ↦ by
    obtain ⟨s, hs, rfl⟩ := hallQ X hX
    exact mem_endPool_of_mem_steps B₁ hs
  have hne_all : Q ++ P₂.map (GenStep.pullback φ) ≠ [] :=
    List.append_ne_nil_of_right_ne_nil Q hne'
  rw [generatesFrom_iff]
  refine ⟨hne_all, (validSteps_append B₁ Q _).mpr ⟨hvQ, validSteps_mono hsubQ hv'⟩, ?_⟩
  rw [getLast_append_right Q hne_all hne', hlast']

/-- **Lemma 12 (`l:injective`, simultaneous form for `discComp`)**:
for injective `φ : Γ₁ → Γ₂`,
`D(A₁ | B₁) ≤ D(φ(A₁) | B₂) + D({φ⁻¹(B) : B ∈ B₂} | B₁)`. -/
theorem injective_transference_discComp_multi
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    (A₁ : Finset Γ₁) (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂)) :
    discComp A₁ B₁ ≤
      discComp (A₁.image φ) B₂ + multiDiscComp (B₂.image (preimageFinset φ)) B₁ := by
  by_cases hA₂ : discComp (A₁.image φ) B₂ = ⊤
  · rw [hA₂, top_add]; exact le_top
  · by_cases hM : multiDiscComp (B₂.image (preimageFinset φ)) B₁ = ⊤
    · rw [hM, add_top]; exact le_top
    · obtain ⟨P₂, hP₂, hlen₂⟩ :=
        exists_generatesFrom_length_eq_discComp (discComp_ne_top_iff.mp hA₂)
      obtain ⟨Q, hQ, hlenQ⟩ := exists_generatesAllFrom_length_eq_multiDiscComp hM
      calc discComp A₁ B₁
          ≤ ((Q ++ P₂.map (GenStep.pullback φ)).length : ℕ∞) :=
            discComp_le (generatesFrom_pullback_compose hφ hP₂ hQ)
        _ = (P₂.length : ℕ∞) + (Q.length : ℕ∞) := by
            simp [List.length_append, add_comm]
        _ = discComp (A₁.image φ) B₂ + multiDiscComp (B₂.image (preimageFinset φ)) B₁ := by
            rw [hlen₂, hlenQ]

/-- **Lemma 12 (`l:injective`, sum form for `discComp`)**:
`D(A₁ | B₁) ≤ D(φ(A₁) | B₂) + ∑ B ∈ B₂, D(φ⁻¹(B) | B₁)`. -/
theorem injective_transference_discComp
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    (A₁ : Finset Γ₁) (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂)) :
    discComp A₁ B₁ ≤
      discComp (A₁.image φ) B₂ + ∑ G ∈ B₂, discComp (preimageFinset φ G) B₁ := by
  calc discComp A₁ B₁
      ≤ discComp (A₁.image φ) B₂ + multiDiscComp (B₂.image (preimageFinset φ)) B₁ :=
        injective_transference_discComp_multi hφ A₁ B₁ B₂
    _ ≤ discComp (A₁.image φ) B₂ + ∑ X ∈ B₂.image (preimageFinset φ), discComp X B₁ :=
        add_le_add_right (multiDiscComp_le_sum_discComp _ B₁) _
    _ ≤ discComp (A₁.image φ) B₂ + ∑ G ∈ B₂, discComp (preimageFinset φ G) B₁ :=
        add_le_add_right (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le) _

/-- **Lemma 12 (`l:injective`, simultaneous form for `interComp`)**:
`D_∩(A₁ | B₁) ≤ D_∩(φ(A₁) | B₂) + D_∩({φ⁻¹(B) : B ∈ B₂} | B₁)`. -/
theorem injective_transference_interComp_multi
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    (A₁ : Finset Γ₁) (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂)) :
    interComp A₁ B₁ ≤
      interComp (A₁.image φ) B₂ + multiInterComp (B₂.image (preimageFinset φ)) B₁ := by
  by_cases hA₂ : interComp (A₁.image φ) B₂ = ⊤
  · rw [hA₂, top_add]; exact le_top
  · by_cases hM : multiInterComp (B₂.image (preimageFinset φ)) B₁ = ⊤
    · rw [hM, add_top]; exact le_top
    · obtain ⟨P₂, hP₂, hcnt₂⟩ :=
        exists_generatesFrom_interCount_eq_interComp (interComp_ne_top_iff.mp hA₂)
      obtain ⟨Q, hQ, hcntQ⟩ := exists_generatesAllFrom_interCount_eq_multiInterComp hM
      calc interComp A₁ B₁
          ≤ (interCount (Q ++ P₂.map (GenStep.pullback φ)) : ℕ∞) :=
            interComp_le (generatesFrom_pullback_compose hφ hP₂ hQ)
        _ = (interCount P₂ : ℕ∞) + (interCount Q : ℕ∞) := by
            simp [add_comm]
        _ = interComp (A₁.image φ) B₂ + multiInterComp (B₂.image (preimageFinset φ)) B₁ := by
            rw [hcnt₂, hcntQ]

/-- **Lemma 12 (`l:injective`, sum form for `interComp`)**:
`D_∩(A₁ | B₁) ≤ D_∩(φ(A₁) | B₂) + ∑ B ∈ B₂, D_∩(φ⁻¹(B) | B₁)`. -/
theorem injective_transference_interComp
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    (A₁ : Finset Γ₁) (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂)) :
    interComp A₁ B₁ ≤
      interComp (A₁.image φ) B₂ + ∑ G ∈ B₂, interComp (preimageFinset φ G) B₁ := by
  calc interComp A₁ B₁
      ≤ interComp (A₁.image φ) B₂ + multiInterComp (B₂.image (preimageFinset φ)) B₁ :=
        injective_transference_interComp_multi hφ A₁ B₁ B₂
    _ ≤ interComp (A₁.image φ) B₂ + ∑ X ∈ B₂.image (preimageFinset φ), interComp X B₁ :=
        add_le_add_right (multiInterComp_le_sum_interComp _ B₁) _
    _ ≤ interComp (A₁.image φ) B₂ + ∑ G ∈ B₂, interComp (preimageFinset φ G) B₁ :=
        add_le_add_right (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le) _

/-- **Lemma 12 (`l:injective`, simultaneous form for `unionComp`)**:
`D_∪(A₁ | B₁) ≤ D_∪(φ(A₁) | B₂) + D_∪({φ⁻¹(B) : B ∈ B₂} | B₁)`. -/
theorem injective_transference_unionComp_multi
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    (A₁ : Finset Γ₁) (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂)) :
    unionComp A₁ B₁ ≤
      unionComp (A₁.image φ) B₂ + multiUnionComp (B₂.image (preimageFinset φ)) B₁ := by
  by_cases hA₂ : unionComp (A₁.image φ) B₂ = ⊤
  · rw [hA₂, top_add]; exact le_top
  · by_cases hM : multiUnionComp (B₂.image (preimageFinset φ)) B₁ = ⊤
    · rw [hM, add_top]; exact le_top
    · obtain ⟨P₂, hP₂, hcnt₂⟩ :=
        exists_generatesFrom_unionCount_eq_unionComp (unionComp_ne_top_iff.mp hA₂)
      obtain ⟨Q, hQ, hcntQ⟩ := exists_generatesAllFrom_unionCount_eq_multiUnionComp hM
      calc unionComp A₁ B₁
          ≤ (unionCount (Q ++ P₂.map (GenStep.pullback φ)) : ℕ∞) :=
            unionComp_le (generatesFrom_pullback_compose hφ hP₂ hQ)
        _ = (unionCount P₂ : ℕ∞) + (unionCount Q : ℕ∞) := by
            simp [add_comm]
        _ = unionComp (A₁.image φ) B₂ + multiUnionComp (B₂.image (preimageFinset φ)) B₁ := by
            rw [hcnt₂, hcntQ]

/-- **Lemma 12 (`l:injective`, sum form for `unionComp`)**:
`D_∪(A₁ | B₁) ≤ D_∪(φ(A₁) | B₂) + ∑ B ∈ B₂, D_∪(φ⁻¹(B) | B₁)`. -/
theorem injective_transference_unionComp
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [DecidableEq Γ₂]
    {φ : Γ₁ → Γ₂} (hφ : Function.Injective φ)
    (A₁ : Finset Γ₁) (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂)) :
    unionComp A₁ B₁ ≤
      unionComp (A₁.image φ) B₂ + ∑ G ∈ B₂, unionComp (preimageFinset φ G) B₁ := by
  calc unionComp A₁ B₁
      ≤ unionComp (A₁.image φ) B₂ + multiUnionComp (B₂.image (preimageFinset φ)) B₁ :=
        injective_transference_unionComp_multi hφ A₁ B₁ B₂
    _ ≤ unionComp (A₁.image φ) B₂ + ∑ X ∈ B₂.image (preimageFinset φ), unionComp X B₁ :=
        add_le_add_right (multiUnionComp_le_sum_unionComp _ B₁) _
    _ ≤ unionComp (A₁.image φ) B₂ + ∑ G ∈ B₂, unionComp (preimageFinset φ G) B₁ :=
        add_le_add_right (Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le) _

/-! ## 4. Lemma 13 (`l:graph_to_circuit`), Remark 14 (`rk:transf`), and Remark 15 -/

/-- Explicit binary representation bijection `Fin (2 ^ n) ≃ Assignment n`. -/
noncomputable def finTwoPowEquiv : (n : ℕ) → Fin (2 ^ n) ≃ Assignment n
  | 0 =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ ⟨0, by decide⟩
      left_inv := fun ⟨u, hu⟩ ↦ by ext; omega
      right_inv := fun x ↦ by funext i; exact Fin.elim0 i }
  | n + 1 =>
    let recEq := finTwoPowEquiv n
    { toFun := fun u ↦ Fin.cases (decide (u.val % 2 = 1))
        (fun k ↦ recEq.toFun ⟨u.val / 2, by
          have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
          omega⟩ k)
      invFun := fun x ↦
        ⟨(if x 0 then 1 else 0) + 2 * (recEq.invFun (fun k : Fin n ↦ x k.succ)).val, by
          have hlt := (recEq.invFun (fun k : Fin n ↦ x k.succ)).isLt
          have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
          cases x 0 <;> dsimp <;> omega⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Fin.ext
        dsimp
        have hu2 : u / 2 < 2 ^ n := by
          have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
          omega
        have hval : (recEq.symm (fun k : Fin n ↦ recEq ⟨u / 2, hu2⟩ k)).val = u / 2 :=
          congrArg Fin.val (recEq.symm_apply_apply ⟨u / 2, hu2⟩)
        change (if decide (u % 2 = 1) = true then 1 else 0) +
          2 * (recEq.symm (fun k : Fin n ↦ recEq ⟨u / 2, hu2⟩ k)).val = u
        rw [hval]
        by_cases hmod : u % 2 = 1
        · rw [decide_eq_true hmod, ite_eq_left rfl]; omega
        · rw [decide_eq_false hmod]; dsimp; omega
      right_inv := fun x ↦ by
        funext i
        refine Fin.cases ?_ ?_ i
        · dsimp; cases hx0 : x 0 <;> simp
        · intro k
          dsimp
          set m := recEq.symm (fun j : Fin n ↦ x j.succ)
          have hdiv : ((if x 0 = true then 1 else 0) + 2 * m.val) / 2 = m.val := by
            cases x 0 <;> dsimp <;> omega
          have hfin : (⟨((if x 0 = true then 1 else 0) + 2 * m.val) / 2,
              by
                have := m.isLt
                have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
                cases x 0 <;> dsimp <;> omega⟩ : Fin (2 ^ n)) = m :=
            Fin.ext hdiv
          change recEq ⟨((if x 0 = true then 1 else 0) + 2 * m.val) / 2, _⟩ k = x k.succ
          rw [hfin]
          exact congrFun (recEq.apply_symm_apply (fun j : Fin n ↦ x j.succ)) k }

/-- Canonical binary encoding bijection `(u, v) ↦ bin(u) ++ bin(v)` between
`Fin (2 ^ n) × Fin (2 ^ n)` and `Assignment (2 * n)`. -/
noncomputable def binaryPairEquiv (n : ℕ) :
    (Fin (2 ^ n) × Fin (2 ^ n)) ≃ Assignment (2 * n) where
  toFun p k :=
    if hk : k.val < n then
      finTwoPowEquiv n p.1 ⟨k.val, hk⟩
    else
      finTwoPowEquiv n p.2 ⟨k.val - n, by omega⟩
  invFun z :=
    ((finTwoPowEquiv n).symm (fun i : Fin n ↦ z ⟨i.val, by omega⟩),
     (finTwoPowEquiv n).symm (fun i : Fin n ↦ z ⟨n + i.val, by omega⟩))
  left_inv := fun ⟨u, v⟩ ↦ by
    ext <;> dsimp
    · have h1 : (fun i : Fin n ↦
          if hk : i.val < n then finTwoPowEquiv n u ⟨i.val, hk⟩
          else finTwoPowEquiv n v ⟨i.val - n, by omega⟩) = finTwoPowEquiv n u := by
        funext i; rw [dite_eq_left i.isLt]
      rw [h1, Equiv.symm_apply_apply]
    · have h2 : (fun i : Fin n ↦
          if hk : n + i.val < n then finTwoPowEquiv n u ⟨n + i.val, hk⟩
          else finTwoPowEquiv n v ⟨n + i.val - n, by omega⟩) = finTwoPowEquiv n v := by
        funext i
        have hnot : ¬ (n + i.val < n) := by omega
        rw [dite_eq_right hnot]
        exact congrArg (finTwoPowEquiv n v) (Fin.ext (by dsimp; omega))
      rw [h2, Equiv.symm_apply_apply]
  right_inv := fun z ↦ by
    funext k
    dsimp
    by_cases hk : k.val < n
    · rw [dite_eq_left hk, Equiv.apply_symm_apply]
    · rw [dite_eq_right hk, Equiv.apply_symm_apply]
      exact congrArg z (Fin.ext (by dsimp; omega))

/-- Left-half coordinate evaluation of `binaryPairEquiv n`. -/
theorem binaryPairEquiv_left {n : ℕ} (p : Fin (2 ^ n) × Fin (2 ^ n)) (i : Fin n) :
    binaryPairEquiv n p (Fin.cast (by omega) (Fin.castAdd n i)) = finTwoPowEquiv n p.1 i := by
  change (if hk : i.val < n then finTwoPowEquiv n p.1 ⟨i.val, hk⟩
    else finTwoPowEquiv n p.2 ⟨i.val - n, by omega⟩) = finTwoPowEquiv n p.1 i
  rw [dite_eq_left i.isLt]

/-- Right-half coordinate evaluation of `binaryPairEquiv n`. -/
theorem binaryPairEquiv_right {n : ℕ} (p : Fin (2 ^ n) × Fin (2 ^ n)) (i : Fin n) :
    binaryPairEquiv n p (Fin.cast (by omega) (Fin.natAdd n i)) = finTwoPowEquiv n p.2 i := by
  have hnot : ¬ (n + i.val < n) := by omega
  change (if hk : n + i.val < n then finTwoPowEquiv n p.1 ⟨n + i.val, hk⟩
    else finTwoPowEquiv n p.2 ⟨n + i.val - n, by omega⟩) = finTwoPowEquiv n p.2 i
  rw [dite_eq_right hnot]
  exact congrArg (finTwoPowEquiv n p.2) (Fin.ext (by dsimp; omega))

/-- Boolean function `f_G : Assignment (2 * n) → Bool` encoding a bipartite graph
`G ⊆ Fin (2 ^ n) × Fin (2 ^ n)` via `binaryPairEquiv n`. -/
noncomputable def graphBoolFn {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    Assignment (2 * n) → Bool :=
  fun z ↦ decide ((binaryPairEquiv n).symm z ∈ G)

/-- Characterization of `graphBoolFn G z = true`. -/
theorem graphBoolFn_eq_true_iff {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (z : Assignment (2 * n)) :
    graphBoolFn G z = true ↔ (binaryPairEquiv n).symm z ∈ G := by
  simp [graphBoolFn]

/-- The true set of `graphBoolFn G` is precisely `G.image (binaryPairEquiv n)`. -/
@[simp] theorem boolTrueSet_graphBoolFn {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    boolTrueSet (graphBoolFn G) = G.image (binaryPairEquiv n) := by
  ext z
  simp only [mem_boolTrueSet, graphBoolFn, decide_eq_true_eq, Finset.mem_image]
  exact ⟨fun h ↦ ⟨(binaryPairEquiv n).symm z, h, Equiv.apply_symm_apply _ z⟩,
    fun ⟨p, hp, hpeq⟩ ↦ by subst hpeq; simpa using hp⟩

/-- Every literal generator in `deMorganGens (2 * n)` pulls back along `binaryPairEquiv n`
to a non-empty union of row stars or column stars in `bipartiteStarGens (2 ^ n) (2 ^ n)`. -/
theorem preimage_deMorganGens_eq_star_union (n : ℕ) :
    ∀ L ∈ deMorganGens (2 * n),
      ∃ S : Finset (Finset (Fin (2 ^ n) × Fin (2 ^ n))),
        S.Nonempty ∧ S ⊆ bipartiteStarGens (2 ^ n) (2 ^ n) ∧
        preimageFinset (binaryPairEquiv n) L = S.biUnion id := by
  intro L hL
  rcases mem_deMorganGens_iff.mp hL with ⟨k, b, rfl⟩
  by_cases hk : k.val < n
  · let U_rows : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun u ↦ finTwoPowEquiv n u ⟨k.val, hk⟩ = b
    have hUne : U_rows.Nonempty := by
      let u₀ := (finTwoPowEquiv n).symm (fun _ ↦ b)
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, by simp [u₀]⟩⟩
    refine ⟨U_rows.image (rowStar (2 ^ n) (2 ^ n)), hUne.image _, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_image.mp hR with ⟨u, _, rfl⟩
      exact rowStar_mem_bipartiteStarGens (2 ^ n) (2 ^ n) u
    · ext ⟨u, v⟩
      simp [binaryPairEquiv, hk, U_rows]
  · let V_cols : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun v ↦ finTwoPowEquiv n v ⟨k.val - n, by omega⟩ = b
    have hVne : V_cols.Nonempty := by
      let v₀ := (finTwoPowEquiv n).symm (fun _ ↦ b)
      exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by simp [v₀]⟩⟩
    refine ⟨V_cols.image (colStar (2 ^ n) (2 ^ n)), hVne.image _, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
      exact colStar_mem_bipartiteStarGens (2 ^ n) (2 ^ n) v
    · ext ⟨u, v⟩
      simp [binaryPairEquiv, hk, V_cols]

/-- **Lemma 13 (`l:graph_to_circuit`, Tight transference from graph complexity to circuit
complexity)**: for every `n` and `G ⊆ Fin (2^n) × Fin (2^n)`,
`D_∩(G | G_{N,N}) ≤ D_∩(φ(G) | B_{2n})`. -/
theorem graph_to_circuit_interComp {n : ℕ} (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    interComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      interComp (G.image (binaryPairEquiv n)) (deMorganGens (2 * n)) := by
  have hpull_zero : ∀ L ∈ deMorganGens (2 * n),
      interComp (preimageFinset (binaryPairEquiv n) L) (bipartiteStarGens (2 ^ n) (2 ^ n)) = 0 := by
    intro L hL
    rcases preimage_deMorganGens_eq_star_union n L hL with ⟨S, hSne, hSsub, heq⟩
    rw [heq]
    obtain ⟨P, hv, hmem, hcnt, _⟩ :=
      mem_endPool_biUnion_zero_inter (bipartiteStarGens (2 ^ n) (2 ^ n)) S id hSne hSsub
    exact nonpos_iff_eq_zero.mp (by simpa [hcnt] using interComp_le_of_mem_endPool hv hmem)
  have htr := injective_transference_interComp (binaryPairEquiv n).injective G
    (bipartiteStarGens (2 ^ n) (2 ^ n)) (deMorganGens (2 * n))
  have hsum : ∑ L ∈ deMorganGens (2 * n),
      interComp (preimageFinset (binaryPairEquiv n) L) (bipartiteStarGens (2 ^ n) (2 ^ n)) = 0 :=
    Finset.sum_eq_zero hpull_zero
  simpa [hsum] using htr

/-- The `(2n + 1)`-bit Boolean function `F(b, z) = if b then f_H(z) else !f_H(z)` from
Remark 14 (`rk:transf`). -/
noncomputable def doubledGraphFn {n : ℕ} (H : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    Assignment (2 * n + 1) → Bool :=
  fun x ↦ if x 0 then graphBoolFn H (fun i ↦ x i.succ) else !graphBoolFn H (fun i ↦ x i.succ)

/-- Restricting the first coordinate of `Assignment (m + 1)` to a fixed bit `b` does not
increase `interComp` for any non-trivial target set. -/
private theorem interComp_cons_bit_le {m : ℕ} (b : Bool) (f : Assignment (m + 1) → Bool)
    (hnt : IsNontrivial (boolTrueSet fun z : Assignment m ↦ f (Fin.cons b z))) :
    interComp (boolTrueSet fun z : Assignment m ↦ f (Fin.cons b z)) (deMorganGens m) ≤
      interComp (boolTrueSet f) (deMorganGens (m + 1)) := by
  let ι : Assignment m → Assignment (m + 1) := fun z ↦ Fin.cons (α := fun _ ↦ Bool) b z
  have hpre_sub : ∀ L ∈ deMorganGens (m + 1),
      preimageFinset ι L ∈ insert ∅ (insert Finset.univ (deMorganGens m)) := by
    intro L hL
    rcases mem_deMorganGens_iff.mp hL with ⟨k, c, rfl⟩
    refine Fin.cases ?_ ?_ k
    · by_cases hbc : b = c
      · have heq : preimageFinset ι (litSet 0 c) = Finset.univ := by
          ext z; simp [ι, hbc]
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have heq : preimageFinset ι (litSet 0 c) = ∅ := by
          ext z; simp [ι, hbc]
        rw [heq]; exact Finset.mem_insert_self _ _
    · intro j
      have heq : preimageFinset ι (litSet j.succ c) = litSet j c := by
        ext z; simp [ι]
      rw [heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (litSet_mem_deMorganGens j c))
  rw [← interComp_insert_univ (deMorganGens m) hnt.ne_univ,
    ← interComp_insert_empty (insert Finset.univ (deMorganGens m)) hnt.nonempty]
  rw [le_interComp_iff]
  intro P hP
  rcases (generatesFrom_iff _ _ _).mp hP with ⟨hne, hv, hlast⟩
  have hsub : (deMorganGens (m + 1)).image (preimageFinset ι) ⊆
      insert ∅ (insert Finset.univ (deMorganGens m)) := fun X hX ↦ by
    rcases Finset.mem_image.mp hX with ⟨L, hL, rfl⟩
    exact hpre_sub L hL
  have hne' : P.map (GenStep.pullback ι) ≠ [] := fun hnil ↦ hne (List.map_eq_nil_iff.mp hnil)
  have hgen : GeneratesFrom (insert ∅ (insert Finset.univ (deMorganGens m)))
      (boolTrueSet fun z ↦ f (Fin.cons b z)) (P.map (GenStep.pullback ι)) := by
    rw [generatesFrom_iff]
    refine ⟨hne', validSteps_mono hsub (validSteps_pullback ι _ hv), ?_⟩
    rw [List.getLast_map hne', GenStep.eval_pullback, hlast]
    ext z; simp [ι]
  simpa [interCount_map_pullback] using interComp_le hgen

/-- **Remark 14 (`rk:transf`, non-trivial graph form)**:
for every non-trivial graph `H ⊆ Fin (2^n) × Fin (2^n)`, the doubled `(2n + 1)`-bit function
`F = doubledGraphFn H` satisfies `2 * D_∩(H | G_{N,N}) ≤ size(F)`. -/
theorem doubledGraphFn_boolSize_ge {n : ℕ} {H : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hH : IsNontrivial H) :
    2 * interComp H (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤ boolSize (doubledGraphFn H) := by
  have hnt_f : IsNontrivial (boolTrueSet (graphBoolFn H)) := by
    rw [boolTrueSet_graphBoolFn, isNontrivial_iff]
    have hH' := (isNontrivial_iff H).mp hH
    refine ⟨by simpa using hH'.1, ?_⟩
    intro huniv
    apply hH'.2
    ext p
    have hmem : binaryPairEquiv n p ∈ H.image (binaryPairEquiv n) := by
      rw [huniv]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨q, hq, hpq⟩
    have := (binaryPairEquiv n).injective hpq
    subst this
    simp [hq]
  have hcons_true : (fun z : Assignment (2 * n) ↦ doubledGraphFn H (Fin.cons true z)) =
      graphBoolFn H := by
    funext z; simp [doubledGraphFn]
  have hcons_false : (fun z : Assignment (2 * n) ↦ !doubledGraphFn H (Fin.cons false z)) =
      graphBoolFn H := by
    funext z; simp [doubledGraphFn]
  have h1 : interComp H (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      boolSizeAnd (doubledGraphFn H) := by
    rw [boolSizeAnd_eq_interComp]
    calc interComp H (bipartiteStarGens (2 ^ n) (2 ^ n))
        ≤ interComp (boolTrueSet (graphBoolFn H)) (deMorganGens (2 * n)) := by
          rw [boolTrueSet_graphBoolFn]; exact graph_to_circuit_interComp H
      _ ≤ interComp (boolTrueSet (doubledGraphFn H)) (deMorganGens (2 * n + 1)) := by
          have h := interComp_cons_bit_le true (doubledGraphFn H) (by rwa [hcons_true])
          rwa [hcons_true] at h
  have h2 : interComp H (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤
      boolSizeOr (doubledGraphFn H) := by
    rw [show boolSizeOr (doubledGraphFn H) = boolSizeAnd (fun x ↦ !doubledGraphFn H x) by
      rw [boolSizeAnd_eq_boolSizeOr_not]
      congr 1; funext x; exact (Bool.not_not _).symm]
    rw [boolSizeAnd_eq_interComp]
    calc interComp H (bipartiteStarGens (2 ^ n) (2 ^ n))
        ≤ interComp (boolTrueSet (graphBoolFn H)) (deMorganGens (2 * n)) := by
          rw [boolTrueSet_graphBoolFn]; exact graph_to_circuit_interComp H
      _ ≤ interComp (boolTrueSet fun x ↦ !doubledGraphFn H x) (deMorganGens (2 * n + 1)) := by
          have h := interComp_cons_bit_le false (fun x ↦ !doubledGraphFn H x)
            (by simpa [hcons_false] using hnt_f)
          simpa [hcons_false] using h
  calc 2 * interComp H (bipartiteStarGens (2 ^ n) (2 ^ n))
      = interComp H (bipartiteStarGens (2 ^ n) (2 ^ n)) +
          interComp H (bipartiteStarGens (2 ^ n) (2 ^ n)) := two_mul _
    _ ≤ boolSizeAnd (doubledGraphFn H) + boolSizeOr (doubledGraphFn H) := add_le_add h1 h2
    _ ≤ boolSize (doubledGraphFn H) := boolSizeAnd_add_boolSizeOr_le_boolSize _

/-- **Remark 14 (`rk:transf`, unconditional form with `O(1)` slack)**:
for every `n ≥ 1` and every graph `H ⊆ Fin (2^n) × Fin (2^n)` (including `∅` and `univ`),
`2 * D_∩(H | G_{N,N}) ≤ size(doubledGraphFn H) + 2`. -/
theorem doubledGraphFn_boolSize_ge_general {n : ℕ} (hn : 1 ≤ n)
    (H : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    2 * interComp H (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤ boolSize (doubledGraphFn H) + 2 := by
  by_cases hnt : IsNontrivial H
  · exact (doubledGraphFn_boolSize_ge hnt).trans le_self_add
  · rw [isNontrivial_iff] at hnt
    by_cases hne : H = ∅
    · subst hne
      have hN2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      have hgen : GeneratesFrom (bipartiteStarGens (2 ^ n) (2 ^ n)) ∅
          [⟨.inter, rowStar (2 ^ n) (2 ^ n) ⟨0, by omega⟩,
            rowStar (2 ^ n) (2 ^ n) ⟨1, by omega⟩⟩] := by
        rw [generatesFrom_iff]
        refine ⟨List.cons_ne_nil _ _, (validSteps_singleton _ _).mpr
          ⟨rowStar_mem_bipartiteStarGens _ _ _, rowStar_mem_bipartiteStarGens _ _ _⟩, ?_⟩
        ext ⟨u, v⟩
        simp only [List.getLast_singleton, GenStep.eval_inter, Finset.mem_inter, mem_rowStar,
          Finset.notMem_empty, iff_false, not_and]
        intro h0 h1
        have : (0 : ℕ) = 1 := by
          have := h0.symm.trans h1
          exact congrArg Fin.val this
        omega
      have hle1 : interComp (∅ : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
          (bipartiteStarGens (2 ^ n) (2 ^ n)) ≤ 1 := by
        simpa using interComp_le hgen
      calc 2 * interComp ∅ (bipartiteStarGens (2 ^ n) (2 ^ n))
          ≤ 2 * 1 := mul_le_mul_right hle1 2
        _ = 2 := mul_one 2
        _ ≤ boolSize (doubledGraphFn ∅) + 2 := le_add_self
    · have huniv : H = Finset.univ := by
        by_contra hnu
        exact hnt ⟨hne, hnu⟩
      subst huniv
      have hpos : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
        ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩
      obtain ⟨P, hv, hmem, hcnt, _⟩ := mem_endPool_biUnion_zero_inter
        (bipartiteStarGens (2 ^ n) (2 ^ n)) Finset.univ (rowStar (2 ^ n) (2 ^ n)) hpos
        (fun i _ ↦ rowStar_mem_bipartiteStarGens _ _ i)
      have hbi : (Finset.univ : Finset (Fin (2 ^ n))).biUnion (rowStar (2 ^ n) (2 ^ n)) =
          Finset.univ := by
        ext ⟨u, v⟩; simp
      rw [hbi] at hmem
      have hzero : interComp (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
          (bipartiteStarGens (2 ^ n) (2 ^ n)) = 0 :=
        nonpos_iff_eq_zero.mp (by simpa [hcnt] using interComp_le_of_mem_endPool hv hmem)
      rw [hzero, mul_zero]
      exact zero_le

/-- **Remark 15 (Part 1, `main.tex:676`)**: converse transference from circuit complexity
to graph complexity: for `1 ≤ n` and every `G ⊆ Fin (2^n) × Fin (2^n)`,
`D(φ(G) | B_{2n}) ≤ D(G | G_{N,N}) + 2 * 2 ^ n * n`. -/
theorem graph_from_circuit_discComp {n : ℕ} (hn : 1 ≤ n)
    (G : Finset (Fin (2 ^ n) × Fin (2 ^ n))) :
    discComp (G.image (binaryPairEquiv n)) (deMorganGens (2 * n)) ≤
      discComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) + ((2 * 2 ^ n * n : ℕ) : ℕ∞) := by
  have hstar_le : ∀ X ∈ bipartiteStarGens (2 ^ n) (2 ^ n),
      discComp (preimageFinset (binaryPairEquiv n).symm X) (deMorganGens (2 * n)) ≤ (n : ℕ∞) := by
    intro X hX
    rcases mem_bipartiteStarGens_iff.mp hX with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · let L : List (Finset (Assignment (2 * n))) :=
        (List.finRange n).map fun i ↦ litSet ⟨i.1, by omega⟩ (finTwoPowEquiv n u i)
      have hLne : L ≠ [] := by
        simp only [L, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]; omega
      obtain ⟨hv, hmem, _, hlen, hinter⟩ := foldInterSteps_valid (deMorganGens (2 * n)) L hLne
        (fun Y hY ↦ by
          rcases List.mem_map.mp hY with ⟨i, _, rfl⟩
          exact litSet_mem_deMorganGens _ _)
      have heq : (foldInterSteps L hLne).2 =
          preimageFinset (binaryPairEquiv n).symm (rowStar (2 ^ n) (2 ^ n) u) := by
        ext z
        rw [hinter, mem_preimageFinset, mem_rowStar]
        constructor
        · intro hall
          apply (finTwoPowEquiv n).injective
          funext i
          have hmem_i : litSet ⟨i.1, by omega⟩ (finTwoPowEquiv n u i) ∈ L :=
            List.mem_map_of_mem (List.mem_finRange i)
          have hz := hall _ hmem_i
          rw [mem_litSet] at hz
          simpa [binaryPairEquiv] using hz
        · intro hu Y hY
          rcases List.mem_map.mp hY with ⟨i, _, rfl⟩
          rw [mem_litSet]
          have : (finTwoPowEquiv n) ((binaryPairEquiv n).symm z).1 i = z ⟨i.1, by omega⟩ := by
            simp [binaryPairEquiv]
          rw [hu] at this
          exact this.symm
      rw [heq] at hmem
      have hgen := generatesFrom_of_mem_endPool hv hmem
      have hlenL : L.length = n := by simp [L]
      let target := preimageFinset (binaryPairEquiv n).symm (rowStar (2 ^ n) (2 ^ n) u)
      calc discComp target (deMorganGens (2 * n))
          ≤ (((foldInterSteps L hLne).1 ++ [GenStep.mk .union target target]).length : ℕ∞) :=
            discComp_le hgen
        _ ≤ (n : ℕ∞) := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact_mod_cast (by omega : (foldInterSteps L hLne).1.length + 1 ≤ n)
    · let L : List (Finset (Assignment (2 * n))) :=
        (List.finRange n).map fun i ↦ litSet ⟨n + i.1, by omega⟩ (finTwoPowEquiv n v i)
      have hLne : L ≠ [] := by
        simp only [L, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]; omega
      obtain ⟨hv, hmem, _, hlen, hinter⟩ := foldInterSteps_valid (deMorganGens (2 * n)) L hLne
        (fun Y hY ↦ by
          rcases List.mem_map.mp hY with ⟨i, _, rfl⟩
          exact litSet_mem_deMorganGens _ _)
      have heq : (foldInterSteps L hLne).2 =
          preimageFinset (binaryPairEquiv n).symm (colStar (2 ^ n) (2 ^ n) v) := by
        ext z
        rw [hinter, mem_preimageFinset, mem_colStar]
        constructor
        · intro hall
          apply (finTwoPowEquiv n).injective
          funext i
          have hmem_i : litSet ⟨n + i.1, by omega⟩ (finTwoPowEquiv n v i) ∈ L :=
            List.mem_map_of_mem (List.mem_finRange i)
          have hz := hall _ hmem_i
          rw [mem_litSet] at hz
          simpa [binaryPairEquiv] using hz
        · intro hv' Y hY
          rcases List.mem_map.mp hY with ⟨i, _, rfl⟩
          rw [mem_litSet]
          have : (finTwoPowEquiv n) ((binaryPairEquiv n).symm z).2 i = z ⟨n + i.1, by omega⟩ := by
            simp [binaryPairEquiv]
          rw [hv'] at this
          exact this.symm
      rw [heq] at hmem
      have hgen := generatesFrom_of_mem_endPool hv hmem
      have hlenL : L.length = n := by simp [L]
      let target := preimageFinset (binaryPairEquiv n).symm (colStar (2 ^ n) (2 ^ n) v)
      calc discComp target (deMorganGens (2 * n))
          ≤ (((foldInterSteps L hLne).1 ++ [GenStep.mk .union target target]).length : ℕ∞) :=
            discComp_le hgen
        _ ≤ (n : ℕ∞) := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact_mod_cast (by omega : (foldInterSteps L hLne).1.length + 1 ≤ n)
  have htr := injective_transference_discComp (binaryPairEquiv n).symm.injective
    (G.image (binaryPairEquiv n)) (deMorganGens (2 * n)) (bipartiteStarGens (2 ^ n) (2 ^ n))
  have himg : (G.image (binaryPairEquiv n)).image (binaryPairEquiv n).symm = G := by
    ext ⟨u, v⟩; simp
  rw [himg] at htr
  have hsum_le : ∑ X ∈ bipartiteStarGens (2 ^ n) (2 ^ n),
      discComp (preimageFinset (binaryPairEquiv n).symm X) (deMorganGens (2 * n)) ≤
      ((2 * 2 ^ n * n : ℕ) : ℕ∞) := by
    calc ∑ X ∈ bipartiteStarGens (2 ^ n) (2 ^ n),
          discComp (preimageFinset (binaryPairEquiv n).symm X) (deMorganGens (2 * n))
        ≤ ∑ _X ∈ bipartiteStarGens (2 ^ n) (2 ^ n), (n : ℕ∞) := Finset.sum_le_sum hstar_le
      _ = ((bipartiteStarGens (2 ^ n) (2 ^ n)).card : ℕ∞) * (n : ℕ∞) := by simp
      _ ≤ ((2 ^ n + 2 ^ n : ℕ) : ℕ∞) * (n : ℕ∞) :=
          mul_le_mul_left (by exact_mod_cast card_bipartiteStarGens_le (2 ^ n) (2 ^ n)) _
      _ = ((2 * 2 ^ n * n : ℕ) : ℕ∞) := by push_cast; ring
  exact htr.trans (add_le_add_right hsum_le _)

/-- **Remark 15 (Part 2, `main.tex:676`)**: for any `n, s` with
`3 * s * ⌈log₂(4 * n + s)⌉ + 1 ≤ 2 ^ n`, there exists a non-empty union of row stars
`G ⊆ Fin (2^n) × Fin (2^n)` that has zero graph intersection complexity (`D_∩(G | G_{N,N}) = 0`)
yet whose Boolean function `f_G` has De Morgan circuit complexity at least `s`
(yielding `Ω(2^n / n)` for `s = ⌊2^n / (9 * n)⌋`). -/
theorem exists_zero_interComp_high_circuit {n s : ℕ}
    (h : 3 * s * Nat.clog 2 (4 * n + s) + 1 ≤ 2 ^ n) :
    ∃ G : Finset (Fin (2 ^ n) × Fin (2 ^ n)),
      G.Nonempty ∧
      interComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) = 0 ∧
      (s : ℕ∞) ≤ boolSize (graphBoolFn G) := by
  let rowUnions : Finset (Finset (Assignment (2 * n))) :=
    (Finset.univ.powerset.filter Finset.Nonempty).image
      fun S : Finset (Fin (2 ^ n)) ↦
        (S.biUnion (rowStar (2 ^ n) (2 ^ n))).image (binaryPairEquiv n)
  have hinj : Set.InjOn
      (fun S : Finset (Fin (2 ^ n)) ↦
        (S.biUnion (rowStar (2 ^ n) (2 ^ n))).image (binaryPairEquiv n))
      ((Finset.univ.powerset.filter Finset.Nonempty : Finset (Finset (Fin (2 ^ n)))) :
        Set (Finset (Fin (2 ^ n)))) := by
    intro S₁ _ S₂ _ heq
    have hbi : S₁.biUnion (rowStar (2 ^ n) (2 ^ n)) = S₂.biUnion (rowStar (2 ^ n) (2 ^ n)) := by
      have := congrArg (Finset.image (binaryPairEquiv n).symm) heq
      simpa [Finset.image_image] using this
    ext u
    have hmem1 : (u, ⟨0, Nat.two_pow_pos n⟩) ∈ S₁.biUnion (rowStar (2 ^ n) (2 ^ n)) ↔ u ∈ S₁ := by
      simp
    have hmem2 : (u, ⟨0, Nat.two_pow_pos n⟩) ∈ S₂.biUnion (rowStar (2 ^ n) (2 ^ n)) ↔ u ∈ S₂ := by
      simp
    rw [← hmem1, ← hmem2, hbi]
  have hcard_row : rowUnions.card = 2 ^ (2 ^ n) - 1 := by
    rw [Finset.card_image_of_injOn hinj]
    have hsplit : (Finset.univ.powerset.filter Finset.Nonempty :
        Finset (Finset (Fin (2 ^ n)))) = Finset.univ.powerset.erase ∅ := by
      ext S
      simp [Finset.nonempty_iff_ne_empty]
    rw [hsplit, Finset.card_erase_of_mem (Finset.empty_mem_powerset _)]
    simp
  have hcard_dm : (deMorganGens (2 * n)).card ≤ 4 * n := by
    have := card_deMorganGens_le (2 * n)
    omega
  have hlow_lt : (lowCompSets (deMorganGens (2 * n)) s).card < rowUnions.card := by
    have h1 := card_lowCompSets_le (deMorganGens (2 * n)) s
    have hclog : Nat.clog 2 ((deMorganGens (2 * n)).card + s) ≤ Nat.clog 2 (4 * n + s) :=
      Nat.clog_mono_right 2 (by omega)
    have hexp : 3 * (s - 1) * Nat.clog 2 ((deMorganGens (2 * n)).card + s) ≤ 2 ^ n - 1 := by
      have ha : 3 * (s - 1) * Nat.clog 2 ((deMorganGens (2 * n)).card + s) ≤
          3 * s * Nat.clog 2 (4 * n + s) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.sub_le s 1)) hclog
      omega
    have h2 : 2 ^ (2 ^ n - 1) < 2 ^ (2 ^ n) - 1 ∨ s ≤ 1 := by
      by_cases hs1 : s ≤ 1
      · exact Or.inr hs1
      · left
        have h2n_ge2 : 2 ≤ 2 ^ n := by
          have : 1 ≤ Nat.clog 2 (4 * n + s) := Nat.clog_pos (by decide) (by omega)
          have : 3 * s * 1 + 1 ≤ 2 ^ n := le_trans (by nlinarith) h
          omega
        have hpow_eq : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hpos : 2 ≤ 2 ^ (2 ^ n - 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (2 ^ n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rcases h2 with hlt_pow | hs1
    · rw [hcard_row]
      exact lt_of_le_of_lt
        (h1.trans (Nat.pow_le_pow_right (by decide) hexp)) hlt_pow
    · have hemp : lowCompSets (deMorganGens (2 * n)) s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        rw [mem_lowCompSets] at hA
        have : (1 : ℕ∞) < (s : ℕ∞) := lt_of_le_of_lt (one_le_discComp A _) hA
        have : 1 < s := by exact_mod_cast this
        omega
      rw [hemp, Finset.card_empty, hcard_row]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have : 2 ≤ 2 ^ (2 ^ n) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) hpos
      omega
  obtain ⟨A, hArow, hAnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlow_lt
  rw [mem_lowCompSets, not_lt] at hAnot
  rcases Finset.mem_image.mp hArow with ⟨S, hS, rfl⟩
  have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
  let G := S.biUnion (rowStar (2 ^ n) (2 ^ n))
  have hGne : G.Nonempty := by
    obtain ⟨u, hu⟩ := hSne
    exact ⟨(u, ⟨0, Nat.two_pow_pos n⟩), Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩⟩
  obtain ⟨P, hv, hmem, hcnt, _⟩ := mem_endPool_biUnion_zero_inter
    (bipartiteStarGens (2 ^ n) (2 ^ n)) S (rowStar (2 ^ n) (2 ^ n)) hSne
    (fun u _ ↦ rowStar_mem_bipartiteStarGens _ _ u)
  have hzero : interComp G (bipartiteStarGens (2 ^ n) (2 ^ n)) = 0 :=
    nonpos_iff_eq_zero.mp (by simpa [hcnt] using interComp_le_of_mem_endPool hv hmem)
  refine ⟨G, hGne, hzero, ?_⟩
  rw [boolSize_eq_discComp, boolTrueSet_graphBoolFn]
  exact hAnot

end Papers.arxiv_2503_14117
