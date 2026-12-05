module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.HittingFormula

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Projective Line Classification and Claim 1 for Two Information Strands (`k = 2`)

Formalizes the projective-line setup and Claim 1 from
Section 3 of Boruchovsky et al., "Making It to First: The Random Access
Problem in DNA Storage" (`arXiv:2501.12274v2`): projective classification of `PG(1, F)`, column
projective counts, and expected hitting-time formulas for rank-2 generator matrices and
projective-point distributions.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Projective line `PG(1, F)` notation, equivalence, and column counts -/

private lemma single_ne_zero {F : Type*} [Field F] (i : Fin 2) :
    (Pi.single i (1 : F) : Fin 2 → F) ≠ 0 := fun h ↦ by
  have h0 : (Pi.single i (1 : F) : Fin 2 → F) i = 0 := congrFun h i
  simp at h0

private lemma slopeVec_ne_zero {F : Type*} [Field F] (c : Fˣ) :
    (fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)) ≠ 0 := fun h ↦ by
  have h0 : (if (0 : Fin 2) = 0 then (1 : F) else (c : F)) = 0 := congrFun h 0
  simp at h0

/-- The projective point `[e₀] = [(1, 0)^T]` in `Projectivization F (Fin 2 → F)`. -/
noncomputable def projE0 (F : Type*) [Field F] : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (Pi.single 0 (1 : F)) (single_ne_zero 0)

theorem projE0_def (F : Type*) [Field F]
    (h : (Pi.single 0 (1 : F) : Fin 2 → F) ≠ 0) :
    projE0 F = Projectivization.mk F (Pi.single 0 (1 : F)) h := by rfl

/-- The projective point `[e₁] = [(0, 1)^T]` in `Projectivization F (Fin 2 → F)`. -/
noncomputable def projE1 (F : Type*) [Field F] : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (Pi.single 1 (1 : F)) (single_ne_zero 1)

theorem projE1_def (F : Type*) [Field F]
    (h : (Pi.single 1 (1 : F) : Fin 2 → F) ≠ 0) :
    projE1 F = Projectivization.mk F (Pi.single 1 (1 : F)) h := by rfl

/-- The projective point `[(1, c)^T]` in `Projectivization F (Fin 2 → F)` for `c : Fˣ`. -/
noncomputable def projSlope (F : Type*) [Field F] (c : Fˣ) :
    Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F))
    (slopeVec_ne_zero c)

theorem projSlope_def (F : Type*) [Field F] (c : Fˣ)
    (h : (fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)) ≠ 0) :
    projSlope F c =
      Projectivization.mk F (fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)) h := by rfl

private lemma mk_single_eq_ite {F : Type*} [Field F] (i : Fin 2)
    (h : (Pi.single i (1 : F) : Fin 2 → F) ≠ 0) :
    Projectivization.mk F (Pi.single i (1 : F)) h =
      if i = 0 then projE0 F else projE1 F := by
  fin_cases i
  · exact (projE0_def F h).symm
  · exact (projE1_def F h).symm

theorem mk_eq_projE0_iff {F : Type*} [Field F] {v : Fin 2 → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv = projE0 F ↔ v 1 = 0 := by
  rw [projE0_def F (single_ne_zero 0), Projectivization.mk_eq_mk_iff']
  exact ⟨fun ⟨a, ha⟩ ↦ by simpa using (congrFun ha 1).symm,
    fun hv1 ↦ ⟨v 0, by ext r; fin_cases r <;> simp [hv1]⟩⟩

theorem mk_eq_projE1_iff {F : Type*} [Field F] {v : Fin 2 → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv = projE1 F ↔ v 0 = 0 := by
  rw [projE1_def F (single_ne_zero 1), Projectivization.mk_eq_mk_iff']
  exact ⟨fun ⟨a, ha⟩ ↦ by simpa using (congrFun ha 0).symm,
    fun hv0 ↦ ⟨v 1, by ext r; fin_cases r <;> simp [hv0]⟩⟩

theorem mk_eq_projSlope_iff {F : Type*} [Field F] {v : Fin 2 → F} (hv : v ≠ 0) (c : Fˣ) :
    Projectivization.mk F v hv = projSlope F c ↔ v 1 = (c : F) * v 0 := by
  rw [projSlope_def F c (slopeVec_ne_zero c), Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hv1 ↦ ⟨v 0, by ext r; fin_cases r <;> simp [hv1, mul_comm]⟩⟩
  have h0 : a * 1 = v 0 := by simpa using congrFun ha 0
  have h1 : a * (c : F) = v 1 := by simpa using congrFun ha 1
  rw [mul_one] at h0; rw [← h0, ← h1, mul_comm]

@[simp] theorem projE0_ne_projE1 (F : Type*) [Field F] : projE0 F ≠ projE1 F := by
  intro h; rw [projE0_def F (single_ne_zero 0), mk_eq_projE1_iff] at h; simp at h

@[simp] theorem projE1_ne_projE0 (F : Type*) [Field F] : projE1 F ≠ projE0 F :=
  (projE0_ne_projE1 F).symm

@[simp] theorem projE0_ne_projSlope (F : Type*) [Field F] (c : Fˣ) :
    projE0 F ≠ projSlope F c := by
  intro h; rw [projE0_def F (single_ne_zero 0), mk_eq_projSlope_iff] at h
  simp [c.ne_zero.symm] at h

@[simp] theorem projSlope_ne_projE0 (F : Type*) [Field F] (c : Fˣ) :
    projSlope F c ≠ projE0 F := (projE0_ne_projSlope F c).symm

@[simp] theorem projE1_ne_projSlope (F : Type*) [Field F] (c : Fˣ) :
    projE1 F ≠ projSlope F c := by
  intro h; rw [projE1_def F (single_ne_zero 1), mk_eq_projSlope_iff] at h; simp at h

@[simp] theorem projSlope_ne_projE1 (F : Type*) [Field F] (c : Fˣ) :
    projSlope F c ≠ projE1 F := (projE1_ne_projSlope F c).symm

@[simp] theorem projSlope_eq_projSlope_iff {F : Type*} [Field F] (c₁ c₂ : Fˣ) :
    projSlope F c₁ = projSlope F c₂ ↔ c₁ = c₂ := by
  rw [projSlope_def F c₁ (slopeVec_ne_zero c₁), mk_eq_projSlope_iff]
  simp [Units.ext_iff, eq_comm]

theorem projSlope_injective (F : Type*) [Field F] : Function.Injective (projSlope F) :=
  fun _ _ h ↦ (projSlope_eq_projSlope_iff _ _).mp h

private noncomputable def projToSum (F : Type*) [Field F] (v : {v : Fin 2 → F // v ≠ 0}) :
    Unit ⊕ Unit ⊕ Fˣ := by
  classical
  exact if hv1 : v.1 1 = 0 then Sum.inl ()
    else if hv0 : v.1 0 = 0 then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr (Units.mk0 (v.1 1 / v.1 0) (div_ne_zero hv1 hv0)))

private lemma projToSum_smul {F : Type*} [Field F] (a b : {v : Fin 2 → F // v ≠ 0}) (t : F)
    (hab : a.1 = t • b.1) : projToSum F a = projToSum F b := by
  classical
  have ht : t ≠ 0 := by rintro rfl; exact a.2 (by simpa using hab)
  have h1 : a.1 1 = 0 ↔ b.1 1 = 0 := by rw [hab]; simp [ht]
  have h0 : a.1 0 = 0 ↔ b.1 0 = 0 := by rw [hab]; simp [ht]
  simp only [projToSum]
  by_cases hb1 : b.1 1 = 0
  · simp [h1.mpr hb1, hb1]
  · have ha1 : a.1 1 ≠ 0 := mt h1.mp hb1
    by_cases hb0 : b.1 0 = 0
    · simp [ha1, hb1, h0.mpr hb0, hb0]
    · have ha0 : a.1 0 ≠ 0 := mt h0.mp hb0
      simp only [ha1, ↓reduceDIte, ha0, hb1, hb0, Sum.inr.injEq, Units.ext_iff, Units.val_mk0]
      rw [hab, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ht]

/-- Equivalence classifying `Projectivization F (Fin 2 → F)` into `[e₀]`, `[e₁]`, and `[(1, c)]`
for `c : Fˣ`. -/
noncomputable def projPointEquiv (F : Type*) [Field F] :
    Projectivization F (Fin 2 → F) ≃ Unit ⊕ Unit ⊕ Fˣ where
  toFun := Projectivization.lift (projToSum F) (projToSum_smul)
  invFun s := match s with
    | Sum.inl () => projE0 F
    | Sum.inr (Sum.inl ()) => projE1 F
    | Sum.inr (Sum.inr c) => projSlope F c
  left_inv P := by
    classical
    induction P using Projectivization.ind with
    | h v hv =>
      dsimp only; rw [Projectivization.lift_mk]; simp only [projToSum]
      by_cases hv1 : v 1 = 0
      · simp [hv1, (mk_eq_projE0_iff hv).mpr hv1]
      · by_cases hv0 : v 0 = 0
        · simp [hv1, hv0, (mk_eq_projE1_iff hv).mpr hv0]
        · simp only [hv1, ↓reduceDIte, hv0]
          exact ((mk_eq_projSlope_iff hv _).mpr (by simp [div_mul_cancel₀ _ hv0])).symm
  right_inv s := by
    classical
    rcases s with u | u | c
    · cases u; dsimp only; rw [projE0_def F (single_ne_zero 0), Projectivization.lift_mk]
      simp [projToSum]
    · cases u; dsimp only; rw [projE1_def F (single_ne_zero 1), Projectivization.lift_mk]
      simp [projToSum]
    · dsimp only; rw [projSlope_def F c (slopeVec_ne_zero c), Projectivization.lift_mk]
      simp [projToSum]

@[simp] theorem projPointEquiv_symm_inl (F : Type*) [Field F] :
    (projPointEquiv F).symm (Sum.inl ()) = projE0 F := by rfl

@[simp] theorem projPointEquiv_symm_inr_inl (F : Type*) [Field F] :
    (projPointEquiv F).symm (Sum.inr (Sum.inl ())) = projE1 F := by rfl

@[simp] theorem projPointEquiv_symm_inr_inr (F : Type*) [Field F] (c : Fˣ) :
    (projPointEquiv F).symm (Sum.inr (Sum.inr c)) = projSlope F c := by rfl

@[simp] theorem projPointEquiv_projE0 (F : Type*) [Field F] :
    projPointEquiv F (projE0 F) = Sum.inl () :=
  (projPointEquiv F).eq_symm_apply.mp rfl

@[simp] theorem projPointEquiv_projE1 (F : Type*) [Field F] :
    projPointEquiv F (projE1 F) = Sum.inr (Sum.inl ()) :=
  (projPointEquiv F).eq_symm_apply.mp rfl

@[simp] theorem projPointEquiv_projSlope (F : Type*) [Field F] (c : Fˣ) :
    projPointEquiv F (projSlope F c) = Sum.inr (Sum.inr c) :=
  (projPointEquiv F).eq_symm_apply.mp rfl

theorem sum_projectivization_fin_two {F M : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (Projectivization F (Fin 2 → F))] [AddCommMonoid M]
    (f : Projectivization F (Fin 2 → F) → M) :
    ∑ P : Projectivization F (Fin 2 → F), f P =
      f (projE0 F) + f (projE1 F) + ∑ c : Fˣ, f (projSlope F c) := by
  let g : Unit ⊕ Unit ⊕ Fˣ → M := fun s ↦ match s with
    | Sum.inl () => f (projE0 F)
    | Sum.inr (Sum.inl ()) => f (projE1 F)
    | Sum.inr (Sum.inr c) => f (projSlope F c)
  rw [Fintype.sum_equiv (projPointEquiv F) f g fun P ↦ by
    obtain ⟨s, rfl⟩ := (projPointEquiv F).symm.surjective P
    rcases s with u | u | c
    · cases u; simp [g]
    · cases u; simp [g]
    · simp [g]]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique,
    ← add_assoc]

theorem sum_erase_projE0 {F M : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (Projectivization F (Fin 2 → F))]
    [DecidableEq (Projectivization F (Fin 2 → F))] [AddCommMonoid M]
    (f : Projectivization F (Fin 2 → F) → M) :
    ∑ P ∈ Finset.univ.erase (projE0 F), f P =
      f (projE1 F) + ∑ c : Fˣ, f (projSlope F c) := by
  have h1 : (Finset.univ.erase (projE0 F) : Finset _) =
      insert (projE1 F) (Finset.univ.image (projSlope F)) := by
    ext P; obtain ⟨s, rfl⟩ := (projPointEquiv F).symm.surjective P
    rcases s with u | u | c <;> [cases u; cases u; skip] <;> simp
  rw [h1, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ projSlope_injective F h)]

theorem sum_erase_projE1 {F M : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype (Projectivization F (Fin 2 → F))]
    [DecidableEq (Projectivization F (Fin 2 → F))] [AddCommMonoid M]
    (f : Projectivization F (Fin 2 → F) → M) :
    ∑ P ∈ Finset.univ.erase (projE1 F), f P =
      f (projE0 F) + ∑ c : Fˣ, f (projSlope F c) := by
  have h1 : (Finset.univ.erase (projE1 F) : Finset _) =
      insert (projE0 F) (Finset.univ.image (projSlope F)) := by
    ext P; obtain ⟨s, rfl⟩ := (projPointEquiv F).symm.surjective P
    rcases s with u | u | c <;> [cases u; cases u; skip] <;> simp
  rw [h1, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ projSlope_injective F h)]

/-- Number of columns in `G : Matrix (Fin 2) (Fin n) F` lying in `[e₀]`. -/
noncomputable def x1Count {F : Type*} [Field F] {n : ℕ}
    (G : Matrix (Fin 2) (Fin n) F) : ℕ :=
  TauCeti.multisetOfCols G (projE0 F)

theorem x1Count_def {F : Type*} [Field F] {n : ℕ} (G : Matrix (Fin 2) (Fin n) F) :
    x1Count G = TauCeti.multisetOfCols G (projE0 F) := by rfl

/-- Number of columns in `G : Matrix (Fin 2) (Fin n) F` lying in `[e₁]`. -/
noncomputable def x2Count {F : Type*} [Field F] {n : ℕ}
    (G : Matrix (Fin 2) (Fin n) F) : ℕ :=
  TauCeti.multisetOfCols G (projE1 F)

theorem x2Count_def {F : Type*} [Field F] {n : ℕ} (G : Matrix (Fin 2) (Fin n) F) :
    x2Count G = TauCeti.multisetOfCols G (projE1 F) := by rfl

/-- Number of columns in `G : Matrix (Fin 2) (Fin n) F` lying in `[(1, c)]`. -/
noncomputable def slopeCount {F : Type*} [Field F] {n : ℕ}
    (G : Matrix (Fin 2) (Fin n) F) (c : Fˣ) : ℕ :=
  TauCeti.multisetOfCols G (projSlope F c)

theorem slopeCount_def {F : Type*} [Field F] {n : ℕ} (G : Matrix (Fin 2) (Fin n) F) (c : Fˣ) :
    slopeCount G c = TauCeti.multisetOfCols G (projSlope F c) := by rfl

theorem x1Count_eq_card_filter_of_col_ne_zero {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    x1Count G = (Finset.univ.filter fun j : Fin n ↦ G 1 j = 0).card := by
  rw [x1Count_def, TauCeti.multisetOfCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, hp⟩ ↦ (mk_eq_projE0_iff h).mp hp,
    fun h1 ↦ ⟨hcol j, (mk_eq_projE0_iff (hcol j)).mpr h1⟩⟩

theorem x2Count_eq_card_filter_of_col_ne_zero {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    x2Count G = (Finset.univ.filter fun j : Fin n ↦ G 0 j = 0).card := by
  rw [x2Count_def, TauCeti.multisetOfCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, hp⟩ ↦ (mk_eq_projE1_iff h).mp hp,
    fun h0 ↦ ⟨hcol j, (mk_eq_projE1_iff (hcol j)).mpr h0⟩⟩

theorem slopeCount_eq_card_filter_of_col_ne_zero {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) (c : Fˣ) :
    slopeCount G c = (Finset.univ.filter fun j : Fin n ↦ G 1 j = (c : F) * G 0 j).card := by
  rw [slopeCount_def, TauCeti.multisetOfCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, hp⟩ ↦ (mk_eq_projSlope_iff h c).mp hp,
    fun hc ↦ ⟨hcol j, (mk_eq_projSlope_iff (hcol j) c).mpr hc⟩⟩

private lemma isNormalized_eq_one_of_smul {F : Type*} [Field F] {u v : Fin 2 → F}
    (hu : u 0 = 1 ∨ (u 0 = 0 ∧ u 1 = 1)) (hv : v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1))
    {a : Fˣ} (ha : a • v = u) : a = 1 := by
  have h0 : (a : F) * v 0 = u 0 := congrFun ha 0
  have h1 : (a : F) * v 1 = u 1 := congrFun ha 1
  rcases hu with hu0 | ⟨hu0, hu1⟩ <;> rcases hv with hv0 | ⟨hv0, hv1⟩
  · exact Units.ext (by simpa [hu0, hv0] using h0)
  · simp [hu0, hv0] at h0
  · simp [hu0, hv0, a.ne_zero] at h0
  · exact Units.ext (by simpa [hu1, hv1] using h1)

private lemma multisetOfCols_eq_card_filter_canonical {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F}
    (hcanon : ∀ j : Fin n, G.col j = Pi.single 0 (1 : F) ∨ G.col j = Pi.single 1 (1 : F) ∨
      ∃ c : Fˣ, G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F))
    {v₀ : Fin 2 → F} (hv₀ : v₀ ≠ 0) (hv_norm : v₀ 0 = 1 ∨ (v₀ 0 = 0 ∧ v₀ 1 = 1)) :
    TauCeti.multisetOfCols G (Projectivization.mk F v₀ hv₀) =
      (Finset.univ.filter fun j : Fin n ↦ G.col j = v₀).card := by
  have hnorm : ∀ j : Fin n, G.col j ≠ 0 ∧ (G.col j 0 = 1 ∨ (G.col j 0 = 0 ∧ G.col j 1 = 1)) := by
    intro j; rcases hcanon j with h | h | ⟨c, h⟩ <;> rw [h]
    · exact ⟨single_ne_zero 0, Or.inl (by simp)⟩
    · exact ⟨single_ne_zero 1, Or.inr ⟨by simp, by simp⟩⟩
    · exact ⟨slopeVec_ne_zero c, Or.inl (by simp)⟩
  rw [TauCeti.multisetOfCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hmk⟩ ↦ ?_, fun heq ↦ ⟨(hnorm j).1, by congr 1⟩⟩
  rw [Projectivization.mk_eq_mk_iff] at hmk; rcases hmk with ⟨a, ha⟩
  simpa [isNormalized_eq_one_of_smul (hnorm j).2 hv_norm ha] using ha.symm

theorem x1Count_eq_card_filter_canonical {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F}
    (hcanon : ∀ j : Fin n, G.col j = Pi.single 0 (1 : F) ∨ G.col j = Pi.single 1 (1 : F) ∨
      ∃ c : Fˣ, G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)) :
    x1Count G = (Finset.univ.filter fun j : Fin n ↦ G.col j = Pi.single 0 (1 : F)).card := by
  rw [x1Count_def, projE0_def F (single_ne_zero 0)]
  exact multisetOfCols_eq_card_filter_canonical hcanon (single_ne_zero 0) (Or.inl (by simp))

theorem x2Count_eq_card_filter_canonical {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F}
    (hcanon : ∀ j : Fin n, G.col j = Pi.single 0 (1 : F) ∨ G.col j = Pi.single 1 (1 : F) ∨
      ∃ c : Fˣ, G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)) :
    x2Count G = (Finset.univ.filter fun j : Fin n ↦ G.col j = Pi.single 1 (1 : F)).card := by
  rw [x2Count_def, projE1_def F (single_ne_zero 1)]
  exact multisetOfCols_eq_card_filter_canonical hcanon (single_ne_zero 1)
    (Or.inr ⟨by simp, by simp⟩)

theorem slopeCount_eq_card_filter_canonical {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F}
    (hcanon : ∀ j : Fin n, G.col j = Pi.single 0 (1 : F) ∨ G.col j = Pi.single 1 (1 : F) ∨
      ∃ c : Fˣ, G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)) (c : Fˣ) :
    slopeCount G c =
      (Finset.univ.filter fun j : Fin n ↦
        G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F)).card := by
  rw [slopeCount_def, projSlope_def F c (slopeVec_ne_zero c)]
  exact multisetOfCols_eq_card_filter_canonical hcanon (slopeVec_ne_zero c) (Or.inl (by simp))

theorem slopeCount_primitive_pow_eq_card_filter {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {G : Matrix (Fin 2) (Fin n) F}
    (hcanon : ∀ j : Fin n, G.col j = Pi.single 0 (1 : F) ∨ G.col j = Pi.single 1 (1 : F) ∨
      ∃ c : Fˣ, G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else (c : F))
    {β : F} (hβ : β ≠ 0) (i : ℕ) :
    slopeCount G (Units.mk0 (β ^ i) (pow_ne_zero i hβ)) =
      (Finset.univ.filter fun j : Fin n ↦
        G.col j = fun r : Fin 2 ↦ if r = 0 then (1 : F) else β ^ i).card :=
  slopeCount_eq_card_filter_canonical hcanon (Units.mk0 (β ^ i) (pow_ne_zero i hβ))

theorem x1Count_add_x2Count_add_sum_slopeCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    x1Count G + x2Count G + ∑ c : Fˣ, slopeCount G c = n := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  let fiber : Projectivization F (Fin 2 → F) → Finset (Fin n) := fun P ↦
    Finset.univ.filter fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j) = P
  have hM : ∀ P, TauCeti.multisetOfCols G P = (fiber P).card := fun P ↦ by
    rw [TauCeti.multisetOfCols_def]; congr 1; ext j; simp [fiber, hcol j]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Projectivization F (Fin 2 → F)))
      fiber := fun P₁ _ P₂ _ hne ↦ Finset.disjoint_left.mpr fun j h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have huniv : Finset.univ.biUnion fiber = Finset.univ := by ext j; simp [fiber]
  rw [x1Count_def, x2Count_def]; simp_rw [slopeCount_def]
  rw [← sum_projectivization_fin_two (TauCeti.multisetOfCols G)]
  simp_rw [hM]; rw [← Finset.card_biUnion hdisj, huniv, Finset.card_fin]

theorem multisetOfCols_lt_of_rank_eq_two {F : Type*} [Field F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2)
    (P : Projectivization F (Fin 2 → F)) :
    TauCeti.multisetOfCols G P < n := by
  classical
  have hle : TauCeti.multisetOfCols G P ≤ n := by
    rw [TauCeti.multisetOfCols_def]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let fiber := Finset.univ.filter fun j : Fin n ↦
    ∃ h : G.col j ≠ 0, Projectivization.mk F (G.col j) h = P
  have hsub_all : fiber = Finset.univ := by
    apply Finset.eq_univ_of_card; rwa [Fintype.card_fin, ← TauCeti.multisetOfCols_def]
  have hspan : Submodule.span F (Set.range G.col) ≤ P.submodule := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hj : j ∈ fiber := by rw [hsub_all]; exact Finset.mem_univ j
    rcases (Finset.mem_filter.mp hj).2 with ⟨h, hP⟩
    have hmem : G.col j ∈ (Projectivization.mk F (G.col j) h).submodule := by
      rw [Projectivization.submodule_mk]; exact Submodule.subset_span (Set.mem_singleton _)
    rwa [hP] at hmem
  have hfin : G.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols, ← P.finrank_submodule]; exact Submodule.finrank_mono hspan
  omega

/-! ### Claim 1: Exact expectation formulas for `k = 2` matrices and distributions -/

private lemma sup_submodule_eq_top_of_ne {F : Type*} [Field F]
    {P Q : Projectivization F (Fin 2 → F)} (hne : P ≠ Q) :
    P.submodule ⊔ Q.submodule = ⊤ := by
  by_contra hntop
  have hlt : Module.finrank F ↥(P.submodule ⊔ Q.submodule) < 2 := by
    have := Submodule.finrank_lt hntop; rwa [Module.finrank_fin_fun] at this
  have hge : 1 ≤ Module.finrank F ↥(P.submodule ⊔ Q.submodule) := by
    rw [← P.finrank_submodule]; exact Submodule.finrank_mono le_sup_left
  have hfin : Module.finrank F ↥(P.submodule ⊔ Q.submodule) = 1 := by omega
  have hP := Submodule.eq_of_le_of_finrank_eq (le_sup_left : P.submodule ≤ _)
    (by rw [P.finrank_submodule, hfin])
  have hQ := Submodule.eq_of_le_of_finrank_eq (le_sup_right : Q.submodule ≤ _)
    (by rw [Q.finrank_submodule, hfin])
  exact hne ((Projectivization.equivSubmodule F (Fin 2 → F)).injective
    (Subtype.ext (hP.trans hQ.symm)))

private lemma notMem_recoveryFamilyPG_iff {F : Type*} [Field F] (i : Fin 2)
    (S : Finset (Projectivization F (Fin 2 → F))) :
    S ∉ recoveryFamilyPG i ↔
      S = ∅ ∨ ∃ P : Projectivization F (Fin 2 → F),
        P ≠ (if i = 0 then projE0 F else projE1 F) ∧ S = {P} := by
  have htarget_eq : (if i = 0 then projE0 F else projE1 F) =
      Projectivization.mk F (Pi.single i (1 : F)) (single_ne_zero i) :=
    (mk_single_eq_ite i (single_ne_zero i)).symm
  constructor
  · intro hnot
    by_cases hS : S = ∅
    · exact Or.inl hS
    · right; obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hall : S = {P} := by
        ext Q; simp only [Finset.mem_singleton]
        refine ⟨fun hQ ↦ ?_, fun hEq ↦ hEq ▸ hP⟩
        by_contra hne
        have hle : P.submodule ⊔ Q.submodule ≤ ⨆ R ∈ S, R.submodule :=
          sup_le (le_biSup (fun R ↦ R.submodule) hP) (le_biSup (fun R ↦ R.submodule) hQ)
        rw [sup_submodule_eq_top_of_ne (Ne.symm hne), top_le_iff] at hle
        exact hnot (by rw [mem_recoveryFamilyPG, hle]; trivial)
      refine ⟨P, fun hEq ↦ hnot ?_, hall⟩
      rw [mem_recoveryFamilyPG]
      exact le_biSup (fun R : Projectivization F (Fin 2 → F) ↦ R.submodule) hP
        (by rw [hEq, htarget_eq, Projectivization.submodule_mk]
            exact Submodule.subset_span (Set.mem_singleton _))
  · rintro (rfl | ⟨P, hne, rfl⟩)
    · exact empty_notMem_recoveryFamilyPG i
    · rw [mem_recoveryFamilyPG]; simp only [Finset.mem_singleton, iSup_iSup_eq_left]; intro hmem
      have hsub : (if i = 0 then projE0 F else projE1 F).submodule ≤ P.submodule := by
        rw [htarget_eq, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact hmem
      have heq : (if i = 0 then projE0 F else projE1 F).submodule = P.submodule :=
        Submodule.eq_of_le_of_finrank_eq hsub (by simp [Projectivization.finrank_submodule])
      exact hne ((Projectivization.equivSubmodule F (Fin 2 → F)).injective (Subtype.ext heq.symm))

private lemma notMem_recoveryFamilyMatrix_of_nonempty {F : Type*} [Field F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) (i : Fin 2)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    S ∉ recoveryFamilyMatrix G i ↔
      ∃ P : Projectivization F (Fin 2 → F),
        P ≠ (if i = 0 then projE0 F else projE1 F) ∧
          ∀ j ∈ S, Projectivization.mk F (G.col j) (hcol j) = P := by
  classical
  have himg_iff : S ∈ recoveryFamilyMatrix G i ↔
      S.image (fun j ↦ Projectivization.mk F (G.col j) (hcol j)) ∈ recoveryFamilyPG i := by
    rw [mem_recoveryFamilyMatrix, mem_recoveryFamilyPG]
    have hspan : Submodule.span F (G.col '' (S : Set (Fin n))) =
        ⨆ P ∈ S.image (fun j ↦ Projectivization.mk F (G.col j) (hcol j)), P.submodule := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
        exact le_biSup (fun P : Projectivization F (Fin 2 → F) ↦ P.submodule)
          (Finset.mem_image_of_mem _ hj) (by
            rw [Projectivization.submodule_mk]; exact Submodule.subset_span (Set.mem_singleton _))
      · refine iSup₂_le fun P hP ↦ ?_
        rcases Finset.mem_image.mp hP with ⟨j, hj, rfl⟩
        rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
    rw [hspan]
  rw [himg_iff, notMem_recoveryFamilyPG_iff i]
  refine ⟨?_, ?_⟩
  · rintro (h0 | ⟨P, hPne, himg⟩)
    · exact absurd (Finset.image_eq_empty.mp h0) hS.ne_empty
    · exact ⟨P, hPne, fun j hj ↦ Finset.mem_singleton.mp (himg ▸ Finset.mem_image_of_mem _ hj)⟩
  · rintro ⟨P, hPne, hall⟩; refine Or.inr ⟨P, hPne, ?_⟩
    obtain ⟨j₀, hj₀⟩ := hS; ext Q; simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨j, hj, hQ⟩ ↦ hQ ▸ hall j hj, fun hQ ↦ ⟨j₀, hj₀, hQ ▸ hall j₀ hj₀⟩⟩

private lemma betaCount_two_eq_subset {F : Type*} [Field F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) (i : Fin 2)
    [DecidableEq (Projectivization F (Fin 2 → F))]
    (pts : Finset (Projectivization F (Fin 2 → F)))
    (hsub : Finset.univ.image (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) ⊆ pts)
    {s : ℕ} (hs : 1 ≤ s) :
    betaCount G i s =
      ∑ P ∈ pts.erase (if i = 0 then projE0 F else projE1 F),
        (TauCeti.multisetOfCols G P).choose s := by
  classical
  let fiber : Projectivization F (Fin 2 → F) → Finset (Fin n) := fun P ↦
    Finset.univ.filter fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j) = P
  have hfiber_card : ∀ P, (fiber P).card = TauCeti.multisetOfCols G P := fun P ↦ by
    rw [TauCeti.multisetOfCols_def]; congr 1; ext j; simp [fiber, hcol j]
  rw [betaCount_eq_card_filter]
  have hset : (Finset.univ.filter fun S : Finset (Fin n) ↦
      S.card = s ∧ S ∉ recoveryFamilyMatrix G i) =
      (pts.erase (if i = 0 then projE0 F else projE1 F)).biUnion fun P ↦
        (fiber P).powersetCard s := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨hcard, hS⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (hcard ▸ hs)
      obtain ⟨P, hPne, hall⟩ := (notMem_recoveryFamilyMatrix_of_nonempty hcol i hSne).mp hS
      obtain ⟨j₀, hj₀⟩ := hSne
      refine ⟨P, ⟨hPne, hsub (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, hall j₀ hj₀⟩)⟩,
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩, hcard⟩
    · rintro ⟨P, ⟨hPne, _⟩, hsubS, rfl⟩
      exact ⟨rfl, (notMem_recoveryFamilyMatrix_of_nonempty hcol i (Finset.card_pos.mp hs)).mpr
        ⟨P, hPne, fun j hj ↦ (Finset.mem_filter.mp (hsubS hj)).2⟩⟩
  rw [hset, Finset.card_biUnion]
  · simp_rw [Finset.card_powersetCard, hfiber_card]
  · intro P₁ _ P₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S hS₁ hS₂
    obtain ⟨hsub₁, hcard₁⟩ := Finset.mem_powersetCard.mp hS₁
    obtain ⟨hsub₂, _⟩ := Finset.mem_powersetCard.mp hS₂
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hcard₁ ▸ hs)
    exact hne ((Finset.mem_filter.mp (hsub₁ hj₀)).2.symm.trans (Finset.mem_filter.mp (hsub₂ hj₀)).2)

theorem betaCount_zero_of_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) {s : ℕ} (hs : 1 ≤ s) :
    betaCount G 0 s = (x2Count G).choose s + ∑ c : Fˣ, (slopeCount G c).choose s := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  rw [betaCount_two_eq_subset hcol 0 Finset.univ (fun P _ ↦ Finset.mem_univ P) hs]
  simp only [↓reduceIte, sum_erase_projE0 (fun P ↦ (TauCeti.multisetOfCols G P).choose s),
    x2Count_def, slopeCount_def]

theorem betaCount_one_of_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hcol : ∀ j : Fin n, G.col j ≠ 0) {s : ℕ} (hs : 1 ≤ s) :
    betaCount G 1 s = (x1Count G).choose s + ∑ c : Fˣ, (slopeCount G c).choose s := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  rw [betaCount_two_eq_subset hcol 1 Finset.univ (fun P _ ↦ Finset.mem_univ P) hs]
  simp only [one_ne_zero, ↓reduceIte,
    sum_erase_projE1 (fun P ↦ (TauCeti.multisetOfCols G P).choose s),
    x1Count_def, slopeCount_def]

private lemma sum_Ico_choose_div_choose {m n : ℕ} (hm : m < n) :
    ∑ s ∈ Finset.Ico 1 n, (m.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (m : ℝ) / ((n : ℝ) - (m : ℝ)) := by
  by_cases hn1 : n ≤ 1
  · obtain rfl : m = 0 := by omega
    obtain rfl : n = 1 := by omega
    simp
  have hn2 : 2 ≤ n := by omega
  let g : ℕ → ℝ := fun s ↦ ((n - s : ℕ) : ℝ) * (m.choose s : ℝ) / ((n - 1).choose s : ℝ)
  have hstep : ∀ s ∈ Finset.Ico 1 n,
      g s - g (s + 1) = ((n : ℝ) - m) * ((m.choose s : ℝ) / ((n - 1).choose s : ℝ)) := by
    intro s hs
    obtain ⟨hs1, hsn⟩ := Finset.mem_Ico.mp hs
    have hden0 : ((n - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    by_cases hlast : s + 1 = n
    · obtain rfl : s = n - 1 := by omega
      have hgn : g (n - 1 + 1) = 0 := by
        have : n - (n - 1 + 1) = 0 := by omega
        simp [g, this]
      rw [hgn, sub_zero]
      simp only [g, Nat.sub_sub_self (by omega : 1 ≤ n), Nat.cast_one, one_mul, Nat.choose_self]
      by_cases hml : m < n - 1
      · simp [Nat.choose_eq_zero_of_lt hml]
      · obtain rfl : m = n - 1 := by omega
        rw [Nat.choose_self, Nat.cast_sub (by omega), Nat.cast_one]; simp
    · have hs1n : s + 1 < n := by omega
      have hden1 : ((n - 1).choose (s + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hsucc1 : (s + 1 : ℝ) ≠ 0 := by positivity
      have hn1s : ((n - 1 : ℕ) : ℝ) - s ≠ 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have : (s : ℝ) + 1 < n := by exact_mod_cast hs1n
        linarith
      have hid_den : ((n - 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          ((n - 1).choose s : ℝ) * (((n - 1 : ℕ) : ℝ) - s) := by
        rw [← Nat.cast_sub (by omega : s ≤ n - 1)]
        exact_mod_cast Nat.choose_succ_right_eq (n - 1) s
      have hid_num : (m.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
          (m.choose s : ℝ) * ((m : ℝ) - s) := by
        by_cases hsm : s ≤ m
        · rw [← Nat.cast_sub hsm]; exact_mod_cast Nat.choose_succ_right_eq m s
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
      have hgs1 : g (s + 1) = ((m : ℝ) - s) * (m.choose s : ℝ) / ((n - 1).choose s : ℝ) := by
        have hns1 : ((n - (s + 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - s := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        dsimp only [g]; rw [hns1]
        calc (((n - 1 : ℕ) : ℝ) - s) * (m.choose (s + 1) : ℝ) / ((n - 1).choose (s + 1) : ℝ)
            = (((n - 1 : ℕ) : ℝ) - s) * ((m.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) /
                (((n - 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp [hden1, hsucc1]
          _ = (((n - 1 : ℕ) : ℝ) - s) * ((m.choose s : ℝ) * ((m : ℝ) - s)) /
                (((n - 1).choose s : ℝ) * (((n - 1 : ℕ) : ℝ) - s)) := by rw [hid_num, hid_den]
          _ = ((m : ℝ) - s) * (m.choose s : ℝ) / ((n - 1).choose s : ℝ) := by
              field_simp [hden0, hn1s]
      change g s - g (s + 1) = _
      rw [hgs1]; dsimp only [g]; rw [Nat.cast_sub (by omega)]; ring
  have hsum_eq : ∑ s ∈ Finset.Ico 1 n, (g s - g (s + 1)) = (m : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hcongr : ∑ k ∈ Finset.range (n - 1), (g (1 + k) - g (1 + k + 1)) =
        ∑ k ∈ Finset.range (n - 1), (g (k + 1) - g (k + 1 + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [Nat.add_comm 1 k]
    rw [hcongr, Finset.sum_range_sub' (fun k ↦ g (k + 1)) (n - 1), show 0 + 1 = 1 by rfl,
      show n - 1 + 1 = n by omega]
    have hg1 : g 1 = m := by
      simp only [g, Nat.choose_one_right]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn1_pos : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2; linarith
      field_simp [hn1_pos]
    have hgn : g n = 0 := by simp [g]
    rw [hg1, hgn, sub_zero]
  have hnm : (n : ℝ) - m ≠ 0 := by have : (m : ℝ) < n := Nat.cast_lt.mpr hm; linarith
  have hmul : ((n : ℝ) - m) * ∑ s ∈ Finset.Ico 1 n, (m.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      m := by rw [Finset.mul_sum, ← Finset.sum_congr rfl hstep, hsum_eq]
  exact (eq_div_iff hnm).mpr (by linarith)

/-- Subset-sum form of Claim 1 expressing `(tauExpMatrix G i).toReal` over any finset `pts`
containing all nonzero projective columns of `G`. -/
theorem toReal_tauExpMatrix_eq_one_add_sum_subset {F : Type*} [Field F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0)
    (i : Fin 2) [DecidableEq (Projectivization F (Fin 2 → F))]
    (pts : Finset (Projectivization F (Fin 2 → F)))
    (hsub : Finset.univ.image (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) ⊆ pts) :
    (tauExpMatrix G i).toReal =
      1 + ∑ P ∈ pts.erase (if i = 0 then projE0 F else projE1 F),
        (TauCeti.multisetOfCols G P : ℝ) / ((n : ℝ) - (TauCeti.multisetOfCols G P : ℝ)) := by
  rw [toReal_tauExpMatrix_eq_one_add_sum_beta hG i]
  have hcongr : ∀ s ∈ Finset.Ico 1 n,
      (betaCount G i s : ℝ) / ((n - 1).choose s : ℝ) =
        ∑ P ∈ pts.erase (if i = 0 then projE0 F else projE1 F),
          ((TauCeti.multisetOfCols G P).choose s : ℝ) / ((n - 1).choose s : ℝ) := fun s hs ↦ by
    rw [betaCount_two_eq_subset hcol i pts hsub (Finset.mem_Ico.mp hs).1]
    push_cast; rw [Finset.sum_div]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun P _ ↦
    sum_Ico_choose_div_choose (multisetOfCols_lt_of_rank_eq_two hG P))

/-- Claim 1: expectation of `τ₀(G)` for any rank-2
matrix `G : Matrix (Fin 2) (Fin n) F` with nonzero columns. -/
theorem toReal_tauExpMatrix_zero_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    (tauExpMatrix G 0).toReal =
      1 + (x2Count G : ℝ) / ((n : ℝ) - (x2Count G : ℝ)) +
        ∑ c : Fˣ, (slopeCount G c : ℝ) / ((n : ℝ) - (slopeCount G c : ℝ)) := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  rw [toReal_tauExpMatrix_eq_one_add_sum_subset hG hcol 0 Finset.univ
    (fun _ _ ↦ Finset.mem_univ _)]
  simp only [↓reduceIte, sum_erase_projE0, ← x2Count_def, ← slopeCount_def, add_assoc]

/-- Claim 1: expectation of `τ₁(G)` for any rank-2 matrix
`G : Matrix (Fin 2) (Fin n) F` with nonzero columns. -/
theorem toReal_tauExpMatrix_one_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    (tauExpMatrix G 1).toReal =
      1 + (x1Count G : ℝ) / ((n : ℝ) - (x1Count G : ℝ)) +
        ∑ c : Fˣ, (slopeCount G c : ℝ) / ((n : ℝ) - (slopeCount G c : ℝ)) := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  rw [toReal_tauExpMatrix_eq_one_add_sum_subset hG hcol 1 Finset.univ
    (fun _ _ ↦ Finset.mem_univ _)]
  simp only [one_ne_zero, ↓reduceIte, sum_erase_projE1, ← x1Count_def, ← slopeCount_def, add_assoc]

theorem tauExpMatrix_zero_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    tauExpMatrix G 0 = ENNReal.ofReal
      (1 + (x2Count G : ℝ) / ((n : ℝ) - (x2Count G : ℝ)) +
        ∑ c : Fˣ, (slopeCount G c : ℝ) / ((n : ℝ) - (slopeCount G c : ℝ))) := by
  rw [← toReal_tauExpMatrix_zero_eq hG hcol,
    ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG 0)]

theorem tauExpMatrix_one_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {G : Matrix (Fin 2) (Fin n) F} (hG : G.rank = 2) (hcol : ∀ j : Fin n, G.col j ≠ 0) :
    tauExpMatrix G 1 = ENNReal.ofReal
      (1 + (x1Count G : ℝ) / ((n : ℝ) - (x1Count G : ℝ)) +
        ∑ c : Fˣ, (slopeCount G c : ℝ) / ((n : ℝ) - (slopeCount G c : ℝ))) := by
  rw [← toReal_tauExpMatrix_one_eq hG hcol,
    ENNReal.ofReal_toReal (tauExpMatrix_ne_top_of_rank_eq hG 1)]

/-! ### Claim 1 for projective-point distributions (Problem 2) -/

private lemma measurable_tauDist_two {F : Type*} [Field F] [Finite F]
    [m : MeasurableSpace (Projectivization F (Fin 2 → F))] (hm : m = ⊤) (i : Fin 2) :
    Measurable (tauDist (F := F) i) := by
  classical
  subst hm
  let _ : MeasurableSpace (Projectivization F (Fin 2 → F)) := ⊤
  let _ : DiscreteMeasurableSpace (Projectivization F (Fin 2 → F)) := ⟨fun _ ↦ trivial⟩
  have heq : tauDist (F := F) i = MeasureTheory.familyHittingTime (recoveryFamilyPG i) := by
    ext ω; rw [tauDist_def, MeasureTheory.familyHittingTime_def]
    simp only [MeasureTheory.prefixFinset_def]
  rw [heq]; exact MeasureTheory.measurable_familyHittingTime (recoveryFamilyPG i)

theorem tauExpDist_eq_one_add_sum {F : Type*} [Field F] [Finite F]
    (μ : PMF (Projectivization F (Fin 2 → F))) (i : Fin 2) :
    let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
    let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
    tauExpDist μ i =
      1 + ∑ P ∈ Finset.univ.erase (if i = 0 then projE0 F else projE1 F),
        μ P * (1 - μ P)⁻¹ := by
  let _ : MeasurableSpace (Projectivization F (Fin 2 → F)) := ⊤
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  let targetP : Projectivization F (Fin 2 → F) := if i = 0 then projE0 F else projE1 F
  let ν : Measure (ℕ → Projectivization F (Fin 2 → F)) :=
    Measure.infinitePiNat fun _ ↦ μ.toMeasure
  have hprob : IsProbabilityMeasure ν := inferInstance
  rw [tauExpDist_eq_lintegral rfl μ i,
    lintegral_toENNReal_eq_tsum_measure_gt ν (measurable_tauDist_two rfl i),
    tsum_eq_add_tsum_ite (0 : ℕ)]
  have h0 : ν {ω | ((0 : ℕ) : WithTop ℕ) < tauDist (F := F) i ω} = 1 := by
    have huniv : {ω : ℕ → Projectivization F (Fin 2 → F) |
        ((0 : ℕ) : WithTop ℕ) < tauDist i ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one) (one_le_tauDist i ω)
    rw [huniv, measure_univ]
  have htail : ∀ k : ℕ,
      ν {ω | ((k + 1 : ℕ) : WithTop ℕ) < tauDist (F := F) i ω} =
        ∑ P ∈ Finset.univ.erase targetP, (μ P) ^ (k + 1) := by
    intro k
    let E : Projectivization F (Fin 2 → F) → Set (ℕ → Projectivization F (Fin 2 → F)) :=
      fun P ↦ {ω | ∀ t ∈ Finset.range (k + 1), ω t = P}
    have hev : {ω : ℕ → Projectivization F (Fin 2 → F) |
        ((k + 1 : ℕ) : WithTop ℕ) < tauDist i ω} = ⋃ P ∈ Finset.univ.erase targetP, E P := by
      ext ω
      have hlt_iff : ((k + 1 : ℕ) : WithTop ℕ) < tauDist i ω ↔
          (Finset.range (k + 1)).image ω ∉ recoveryFamilyPG i := by
        rw [← coe_succ_le_tauDist_iff]
        cases tauDist i ω with
        | top => exact ⟨fun _ ↦ le_top, fun _ ↦ WithTop.natCast_lt_top (k + 1)⟩
        | coe m =>
          exact WithTop.coe_lt_coe.trans (Nat.succ_le_iff.symm.trans WithTop.coe_le_coe.symm)
      rw [Set.mem_ofPred_eq, hlt_iff, notMem_recoveryFamilyPG_iff i]
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop, E]
      refine ⟨?_, ?_⟩
      · rintro (h0 | ⟨P, hPne, himg⟩)
        · simp [Finset.image_eq_empty] at h0
        · exact ⟨P, hPne, fun t ht ↦ Finset.mem_singleton.mp (himg ▸ Finset.mem_image_of_mem ω ht)⟩
      · rintro ⟨P, hPne, hE⟩; refine Or.inr ⟨P, hPne, ?_⟩; ext Q
        simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨t, ht, hω⟩ ↦ hω ▸ hE t ht,
          fun hQ ↦ ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k),
            (hE 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans hQ.symm⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ.erase targetP : Set _) E :=
      fun P₁ _ P₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne ((h1 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).symm.trans
          (h2 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))))
    have hpre_eq : ∀ P, E P = (Finset.range (k + 1)).restrict ⁻¹'
        (Set.univ.pi fun _ ↦ ({P} : Set _)) := fun P ↦ by ext ω; simp [E, Finset.restrict_def]
    have hmeasE : ∀ P, MeasurableSet (E P) := fun P ↦
      (hpre_eq P).symm ▸ (MeasurableSet.univ_pi fun _ ↦
        MeasurableSpace.measurableSet_top).preimage (Finset.measurable_restrict _)
    have hμE : ∀ P, ν (E P) = (μ P) ^ (k + 1) := fun P ↦ by
      rw [hpre_eq P, ← Measure.map_apply (Finset.measurable_restrict _)
        (MeasurableSet.univ_pi fun _ ↦ MeasurableSpace.measurableSet_top),
        Measure.infinitePiNat_map_restrict _ (Finset.range (k + 1)),
        Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_range, PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top]
    rw [hev, measure_biUnion_finset hdisj (fun P _ ↦ hmeasE P)]
    exact Finset.sum_congr rfl fun P _ ↦ hμE P
  dsimp only
  have hshift :
      (∑' k : ℕ, ite (k = 0) (0 : ℝ≥0∞) (ν {ω | ((k : ℕ) : WithTop ℕ) < tauDist i ω})) =
        ∑' k : ℕ, ν {ω | ((k + 1 : ℕ) : WithTop ℕ) < tauDist i ω} := by
    refine (Nat.succ_injective.tsum_eq (f := fun k : ℕ ↦
      ite (k = 0) (0 : ℝ≥0∞) (ν {ω | ((k : ℕ) : WithTop ℕ) < tauDist i ω}))
      fun k hk ↦ ?_).symm.trans (tsum_congr fun k ↦ by simp)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hk
    · exact ⟨k - 1, Nat.succ_pred_eq_of_pos hk0⟩
  refine congrArg₂ (· + ·) h0 ?_
  calc (∑' k : ℕ, @ite ℝ≥0∞ (k = 0) (Classical.propDecidable _) 0
          (ν {ω | ((k : ℕ) : WithTop ℕ) < tauDist i ω}))
      = ∑' k : ℕ, ite (k = 0) (0 : ℝ≥0∞) (ν {ω | ((k : ℕ) : WithTop ℕ) < tauDist i ω}) :=
          tsum_congr fun k ↦ by split_ifs <;> rfl
    _ = ∑' k : ℕ, ν {ω | ((k + 1 : ℕ) : WithTop ℕ) < tauDist i ω} := hshift
    _ = ∑' k : ℕ, ∑ P ∈ Finset.univ.erase targetP, (μ P) ^ (k + 1) :=
        tsum_congr fun k ↦ htail k
    _ = ∑ P ∈ Finset.univ.erase targetP, ∑' k : ℕ, (μ P) ^ (k + 1) :=
        Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
    _ = ∑ P ∈ Finset.univ.erase targetP, μ P * (1 - μ P)⁻¹ :=
        Finset.sum_congr rfl fun P _ ↦ ENNReal.tsum_geometric_add_one (μ P)

theorem tauExpDist_zero_eq_ennreal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (μ : PMF (Projectivization F (Fin 2 → F))) :
    tauExpDist μ 0 =
      1 + μ (projE1 F) * (1 - μ (projE1 F))⁻¹ +
        ∑ c : Fˣ, μ (projSlope F c) * (1 - μ (projSlope F c))⁻¹ := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  rw [tauExpDist_eq_one_add_sum μ 0]; simp only [↓reduceIte, sum_erase_projE0, add_assoc]

theorem tauExpDist_one_eq_ennreal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (μ : PMF (Projectivization F (Fin 2 → F))) :
    tauExpDist μ 1 =
      1 + μ (projE0 F) * (1 - μ (projE0 F))⁻¹ +
        ∑ c : Fˣ, μ (projSlope F c) * (1 - μ (projSlope F c))⁻¹ := by
  let _ : Fintype (Projectivization F (Fin 2 → F)) := Fintype.ofFinite _
  let _ : DecidableEq (Projectivization F (Fin 2 → F)) := Classical.decEq _
  rw [tauExpDist_eq_one_add_sum μ 1]
  simp only [one_ne_zero, ↓reduceIte, sum_erase_projE1, add_assoc]

private lemma mul_one_sub_inv_eq_ofReal {p : ℝ≥0∞} (hp_le : p ≤ 1) (hp_lt : p.toReal < 1) :
    p * (1 - p)⁻¹ = ENNReal.ofReal (p.toReal / (1 - p.toReal)) := by
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_le
  have hp_real : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_ne_top
  have h1sub : 1 - p = ENNReal.ofReal (1 - p.toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, hp_real]
  have hpos : 0 < 1 - p.toReal := by linarith
  rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, hp_real, ← h1sub]

private lemma ennreal_one_add_terms_eq_ofReal {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {p : ℝ≥0∞} {q : Fˣ → ℝ≥0∞} (hp_le : p ≤ 1) (hp_lt : p.toReal < 1)
    (hq_le : ∀ c, q c ≤ 1) (hq_lt : ∀ c, (q c).toReal < 1) :
    1 + p * (1 - p)⁻¹ + ∑ c : Fˣ, q c * (1 - q c)⁻¹ =
      ENNReal.ofReal (1 + p.toReal / (1 - p.toReal) +
        ∑ c : Fˣ, (q c).toReal / (1 - (q c).toReal)) := by
  rw [mul_one_sub_inv_eq_ofReal hp_le hp_lt]
  have hq_eq : ∀ c : Fˣ, q c * (1 - q c)⁻¹ =
      ENNReal.ofReal ((q c).toReal / (1 - (q c).toReal)) :=
    fun c ↦ mul_one_sub_inv_eq_ofReal (hq_le c) (hq_lt c)
  have hq_nn : ∀ c ∈ (Finset.univ : Finset Fˣ),
      0 ≤ (q c).toReal / (1 - (q c).toReal) :=
    fun c _ ↦ div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hq_lt c).le)
  have hp_nn : 0 ≤ p.toReal / (1 - p.toReal) :=
    div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hp_lt.le)
  rw [Finset.sum_congr rfl fun c _ ↦ hq_eq c, ← ENNReal.ofReal_sum_of_nonneg hq_nn,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hp_nn,
    ← ENNReal.ofReal_add (add_nonneg zero_le_one hp_nn) (Finset.sum_nonneg hq_nn)]

theorem tauExpDist_zero_eq_ofReal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (μ : PMF (Projectivization F (Fin 2 → F)))
    (hp2 : (μ (projE1 F)).toReal < 1) (hq : ∀ c : Fˣ, (μ (projSlope F c)).toReal < 1) :
    tauExpDist μ 0 = ENNReal.ofReal
      (1 + (μ (projE1 F)).toReal / (1 - (μ (projE1 F)).toReal) +
        ∑ c : Fˣ, (μ (projSlope F c)).toReal / (1 - (μ (projSlope F c)).toReal)) := by
  rw [tauExpDist_zero_eq_ennreal]
  exact ennreal_one_add_terms_eq_ofReal (μ.coe_le_one _) hp2 (fun c ↦ μ.coe_le_one _) hq

theorem tauExpDist_one_eq_ofReal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (μ : PMF (Projectivization F (Fin 2 → F)))
    (hp1 : (μ (projE0 F)).toReal < 1) (hq : ∀ c : Fˣ, (μ (projSlope F c)).toReal < 1) :
    tauExpDist μ 1 = ENNReal.ofReal
      (1 + (μ (projE0 F)).toReal / (1 - (μ (projE0 F)).toReal) +
        ∑ c : Fˣ, (μ (projSlope F c)).toReal / (1 - (μ (projSlope F c)).toReal)) := by
  rw [tauExpDist_one_eq_ennreal]
  exact ennreal_one_add_terms_eq_ofReal (μ.coe_le_one _) hp1 (fun c ↦ μ.coe_le_one _) hq

theorem lt_one_of_TmaxDist_lt_top {F : Type*} [Field F] [Finite F]
    {μ : PMF (Projectivization F (Fin 2 → F))} (hfin : TmaxDist F 2 μ < ⊤) :
    (μ (projE0 F)).toReal < 1 ∧ (μ (projE1 F)).toReal < 1 ∧
      ∀ c : Fˣ, (μ (projSlope F c)).toReal < 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have h0 : tauExpDist μ 0 < ⊤ := (tauExpDist_le_TmaxDist μ 0).trans_lt hfin
  have h1 : tauExpDist μ 1 < ⊤ := (tauExpDist_le_TmaxDist μ 1).trans_lt hfin
  have hlt_one : ∀ P : Projectivization F (Fin 2 → F),
      μ P * (1 - μ P)⁻¹ < ⊤ → (μ P).toReal < 1 := fun P hP ↦ by
    have hlt : μ P < 1 := lt_of_le_of_ne (μ.coe_le_one P) fun heq ↦ by rw [heq] at hP; simp at hP
    exact ((ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) ENNReal.one_ne_top).mpr hlt).trans_eq
      ENNReal.toReal_one
  rw [tauExpDist_zero_eq_ennreal] at h0; rw [tauExpDist_one_eq_ennreal] at h1
  refine ⟨hlt_one _ ?_, hlt_one _ ?_, fun c ↦ hlt_one _ ?_⟩
  · exact lt_of_le_of_lt (le_trans le_add_self le_self_add) h1
  · exact lt_of_le_of_lt (le_trans le_add_self le_self_add) h0
  · exact lt_of_le_of_lt (le_trans (Finset.single_le_sum
      (f := fun d : Fˣ ↦ μ (projSlope F d) * (1 - μ (projSlope F d))⁻¹)
      (fun _ _ ↦ bot_le) (Finset.mem_univ c)) le_add_self) h0

end Papers.arxiv_2501_12274
