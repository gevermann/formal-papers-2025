module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.PointMutations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointed Mutation Chains Realizing All Mutation Types (`lem:all-mutations`)

Formalization of `MutationChain.HasMutationOfType` and the construction of pointed mutation chains
realizing all mutation types `(j, k)` (`exists_pointed_mutationChain_allTypes`,
`lem_all_mutations`, `lem_all_mutations_seq`) from Section 4 (`sec:g-space`) of Streltsova–Wagner
(`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `MutationChain.HasMutationOfType`, `MutationChain.hasMutationOfType_refl`,
  `MutationChain.hasMutationOfType_step`: predicate that a mutation chain realizes type `(j, k)`.
- `exists_pointed_mutationChain_allTypes`: pointed chain realizing all `1 ≤ j ≤ r - 1` and
  `0 ≤ k ≤ n - r`.
- `lem_all_mutations`, `lem_all_mutations_seq`: Lemma `lem:all-mutations` (L747–754) in both
  chain and sequence-indexed forms.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 4 (`sec:g-space`, L747–754, L769–779): `exists_pointed_mutationChain_allTypes`,
  `lem_all_mutations`, `lem_all_mutations_seq`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

section AllMutationTypes

/-- Predicate asserting that some single-mutation step in `C : MutationChain V W` is of type
`(j, k)`. -/
def MutationChain.HasMutationOfType {n r : ℕ} :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W → ℕ → ℕ → Prop
  | _, _, .refl _ _, _, _ => False
  | V, _, .step (U := U) _ rest, j, k =>
    IsMutationOfType V U j k ∨ rest.HasMutationOfType j k

@[simp]
lemma MutationChain.hasMutationOfType_refl {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (hV : TauCeti.InGeneralPosition V) (j k : ℕ) :
    (MutationChain.refl V hV).HasMutationOfType j k ↔ False := by rfl

@[simp]
lemma MutationChain.hasMutationOfType_step {n r : ℕ} {V U W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {hR : R.card = r} (hmut : IsSingleMutation V U R hR)
    (rest : MutationChain U W) (j k : ℕ) :
    (MutationChain.step hmut rest).HasMutationOfType j k ↔
      IsMutationOfType V U j k ∨ rest.HasMutationOfType j k := by rfl

private def concatChain {n r : ℕ} :
    ∀ {V U W : Fin n → Fin r → ℝ}, MutationChain V U → MutationChain U W → MutationChain V W
  | _, _, _, .refl _ _, C₂ => C₂
  | _, _, _, .step hmut rest, C₂ => .step hmut (concatChain rest C₂)

private lemma concatChain_allInHalfspace {n r : ℕ} {u : Fin r → ℝ}
    {V U W : Fin n → Fin r → ℝ} {C₁ : MutationChain V U} {C₂ : MutationChain U W}
    (h₁ : C₁.AllInHalfspace u) (h₂ : C₂.AllInHalfspace u) :
    (concatChain C₁ C₂).AllInHalfspace u := by
  induction C₁ with
  | refl _ _ => exact h₂
  | step hmut rest ih =>
    rw [concatChain, MutationChain.allInHalfspace_step]
    have h₁' := (MutationChain.allInHalfspace_step u hmut rest).mp h₁
    exact ⟨h₁'.1, ih h₁'.2 h₂⟩

private lemma concatChain_hasMutationOfType_left {n r : ℕ} {V U W : Fin n → Fin r → ℝ}
    {C₁ : MutationChain V U} (C₂ : MutationChain U W) {j k : ℕ}
    (h : C₁.HasMutationOfType j k) : (concatChain C₁ C₂).HasMutationOfType j k := by
  induction C₁ with
  | refl _ _ => exact h.elim
  | @step V' U' W' R hR hmut rest ih =>
    rw [concatChain, MutationChain.hasMutationOfType_step]
    rcases (MutationChain.hasMutationOfType_step hmut rest j k).mp h with hstep | hrest
    · exact Or.inl hstep
    · exact Or.inr (ih C₂ hrest)

private lemma concatChain_hasMutationOfType_right {n r : ℕ} {V U W : Fin n → Fin r → ℝ}
    (C₁ : MutationChain V U) {C₂ : MutationChain U W} {j k : ℕ}
    (h : C₂.HasMutationOfType j k) : (concatChain C₁ C₂).HasMutationOfType j k := by
  induction C₁ with
  | refl _ _ => exact h
  | step hmut rest ih =>
    rw [concatChain, MutationChain.hasMutationOfType_step]
    exact Or.inr (ih h)

private lemma det_updateRow_finset_sum_pm {ι : Type*} {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (p₀ : Fin r) (s : Finset ι) (f : ι → Fin r → ℝ) :
    (A.updateRow p₀ (∑ j ∈ s, f j)).det = ∑ j ∈ s, (A.updateRow p₀ (f j)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (A.updateRow p₀ (0 : Fin r → ℝ)).det = 0 := by
      have h := Matrix.det_updateRow_smul A p₀ 0 0
      simpa using h
    simpa using hz
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Matrix.det_updateRow_add, ih, Finset.sum_insert hj]

private noncomputable def minorLinearCoeffPM {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) (j : Fin r) : ℝ :=
  ((Matrix.of fun p q ↦ M (R.orderEmbOfFin hR p) q).updateRow
    ((R.orderIsoOfFin hR).symm ⟨k, hk⟩) (Pi.single j 1)).det

private lemma minorDet_update_eq_dotProduct_pm {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) (x : Fin r → ℝ) :
    minorDet (Function.update M k x) R hR = minorLinearCoeffPM M k R hR hk ⬝ᵥ x := by
  let A₀ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun p q ↦ M (R.orderEmbOfFin hR p) q
  let p₀ : Fin r := (R.orderIsoOfFin hR).symm ⟨k, hk⟩
  have hp₀_emb : R.orderEmbOfFin hR p₀ = k :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨k, hk⟩)
  have hmat : (Matrix.of fun p q ↦ Function.update M k x (R.orderEmbOfFin hR p) q) =
      A₀.updateRow p₀ x := by
    ext p q
    by_cases hp : p = p₀
    · subst hp; simp [hp₀_emb]
    · have hne : R.orderEmbOfFin hR p ≠ k := fun h ↦
        hp ((R.orderEmbOfFin hR).injective (h.trans hp₀_emb.symm))
      simp [A₀, hne, hp]
  have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℝ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  rw [minorDet_def, hmat]
  conv_lhs => rw [hx, det_updateRow_finset_sum_pm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_updateRow_smul, mul_comm]
  rfl

private lemma minorDet_update_of_notMem_pm {n r : ℕ} (M : Fin n → Fin r → ℝ) {k : Fin n}
    (x : Fin r → ℝ) {R : Finset (Fin n)} (hR : R.card = r) (hk : k ∉ R) :
    minorDet (Function.update M k x) R hR = minorDet M R hR := by
  rw [minorDet_def, minorDet_def]
  congr 1; ext p q
  have hne : R.orderEmbOfFin hR p ≠ k := fun h ↦ hk (h ▸ Finset.orderEmbOfFin_mem R hR p)
  simp [hne]

private noncomputable def minorPolyPM {n d : ℕ} (M : Fin n → Fin (d + 1) → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = d + 1) (hk : k ∈ R) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (minorLinearCoeffPM M k R hR hk 0) +
    ∑ a : Fin d, MvPolynomial.C (minorLinearCoeffPM M k R hR hk a.succ) * MvPolynomial.X a

private lemma eval_minorPolyPM {n d : ℕ} (M : Fin n → Fin (d + 1) → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = d + 1) (hk : k ∈ R) (y : Fin d → ℝ) :
    MvPolynomial.eval y (minorPolyPM M k R hR hk) =
      minorDet (Function.update M k (Fin.cons 1 y)) R hR := by
  rw [minorDet_update_eq_dotProduct_pm M k R hR hk, dotProduct, Fin.sum_univ_succ]
  simp [minorPolyPM, mul_comm]

private lemma linearIndependent_moment_plane (d' : ℕ) :
    let d := d' + 1
    let Q : Fin d → Fin d → ℝ := fun a ↦ Fin.cons 0 (fun m : Fin d' ↦ (a : ℝ) ^ (m.1 + 1))
    LinearIndependent ℝ (pointLift Q) := by
  intro d Q
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  let f : Fin d → ℝ := fun a ↦ (a : ℝ)
  let Vm : Matrix (Fin d) (Fin d) ℝ := Matrix.vandermonde f
  have hVm_det : Vmᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact fun a b h ↦ Fin.ext (Nat.cast_injective h)
  have hmul : Vmᵀ *ᵥ c = 0 := by
    ext b
    simp only [Vm, f, Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Fin.cases ?_ (fun m ↦ ?_) b
    · have h0 := congrFun hsum 0
      simpa [pointLift_def, Finset.sum_apply, smul_eq_mul, mul_comm] using h0
    · have hm := congrFun hsum m.succ.succ
      simpa [Q, pointLift_def, Finset.sum_apply, smul_eq_mul, mul_comm] using hm
  exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hVm_det hmul) i

private lemma minorDet_ne_zero_of_linearIndependent {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r)
    (hli : LinearIndependent ℝ (fun i : R ↦ V i.1)) :
    minorDet V R hR ≠ 0 := by
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ V (R.orderEmbOfFin hR a) b
  have hM_li : LinearIndependent ℝ M := by
    let e : Fin r → R := fun a ↦ ⟨R.orderEmbOfFin hR a, Finset.orderEmbOfFin_mem R hR a⟩
    have he_inj : Function.Injective e := fun a b h ↦
      (R.orderEmbOfFin hR).injective (congrArg Subtype.val h)
    exact hli.comp e he_inj
  rw [minorDet_def]
  exact det_ne_zero_of_linearIndependent M hM_li

private lemma linearIndependent_of_minorDet_ne_zero {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (R : Finset (Fin n)) (hR : R.card = r) (hdet : minorDet V R hR ≠ 0) :
    LinearIndependent ℝ (fun i : R ↦ V i.1) := by
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ V (R.orderEmbOfFin hR a) b
  have hM_det : Mᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    simpa [M, minorDet_def] using hdet
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  let c' : Fin r → ℝ := fun a ↦ c ⟨R.orderEmbOfFin hR a, Finset.orderEmbOfFin_mem R hR a⟩
  have hmul : Mᵀ *ᵥ c' = 0 := by
    ext b
    simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum_b := congrFun hsum b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_b
    rw [← hsum_b]
    refine Finset.sum_bij (fun a _ ↦ ⟨R.orderEmbOfFin hR a, Finset.orderEmbOfFin_mem R hR a⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ (R.orderEmbOfFin hR).injective (congrArg Subtype.val h))
      (fun x _ ↦ ⟨(R.orderIsoOfFin hR).symm x, Finset.mem_univ _,
        (R.orderIsoOfFin hR).apply_symm_apply x⟩)
      (fun a _ ↦ mul_comm _ _)
  have hc' : c' = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM_det hmul
  intro x
  have hx := congrFun hc' ((R.orderIsoOfFin hR).symm x)
  have happly : R.orderEmbOfFin hR ((R.orderIsoOfFin hR).symm x) = x.1 :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply x)
  simpa [c', happly] using hx

private lemma exists_pointed_singleMutation_of_type (d' n j k : ℕ)
    (hn : d' + 2 ≤ n) (hj1 : 1 ≤ j) (hjd : j ≤ d' + 1) (hk : k ≤ n - (d' + 2)) :
    ∃ (V W : Fin n → Fin (d' + 2) → ℝ) (R : Finset (Fin n)) (hR : R.card = d' + 2),
      IsSingleMutation V W R hR ∧
      IsMutationOfType V W j k ∧
      (∀ i : Fin n, 0 < (Pi.single 0 (1 : ℝ) : Fin (d' + 2) → ℝ) ⬝ᵥ V i) ∧
      (∀ i : Fin n, 0 < (Pi.single 0 (1 : ℝ) : Fin (d' + 2) → ℝ) ⬝ᵥ W i) := by
  classical
  let d : ℕ := d' + 1
  have hd : 1 ≤ d := Nat.succ_pos d'
  let Q : Fin d → Fin d → ℝ := fun a ↦ Fin.cons 0 (fun m : Fin d' ↦ (a : ℝ) ^ (m.1 + 1))
  have hQ : LinearIndependent ℝ (pointLift Q) := linearIndependent_moment_plane d'
  let q : Fin d ↪ Fin n :=
    { toFun := fun a ↦ ⟨a.1 + 1, by
        have ha : a.1 < d := a.2
        dsimp only [d] at ha
        omega⟩
      inj' := fun a b h ↦ by
        have hval : a.1 + 1 = b.1 + 1 := congrArg Fin.val h
        exact Fin.ext (Nat.succ.inj hval) }
  let p0 : Fin n := ⟨0, by omega⟩
  have hp0_val : p0.1 = 0 := rfl
  have hq_val : ∀ a : Fin d, (q a).1 = a.1 + 1 := fun _ ↦ rfl
  have hp0 : p0 ∉ Set.range q := by
    rintro ⟨a, ha⟩
    have hval := congrArg Fin.val ha
    rw [hq_val, hp0_val] at hval
    omega
  let R : Finset (Fin n) := insert p0 (Finset.univ.image q)
  have hp0_mem : p0 ∉ Finset.univ.image q := by simpa using hp0
  have hR : R.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hp0_mem, Finset.card_image_of_injective _ q.injective,
      Finset.card_fin]
  have hmem_R_iff : ∀ i : Fin n, i ∈ R ↔ i.1 ≤ d := fun i ↦ by
    simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · rw [hp0_val]; exact Nat.zero_le d
      · rw [hq_val]; exact Nat.succ_le_of_lt a.2
    · intro hi
      rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
      · left; exact Fin.ext hi0.symm
      · right
        refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
        rw [hq_val]
        dsimp only
        omega
  let σ : Finset (Fin d) := Finset.univ.filter fun a : Fin d ↦ a.1 < d - j + 1
  have hσ_card : σ.card = d - j + 1 := by
    have hbij : σ.card = (Finset.range (d - j + 1)).card := by
      refine Finset.card_bij (fun a _ ↦ a.1)
        (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
        (fun a _ b _ h ↦ Fin.ext h)
        (fun b hb ↦ ⟨⟨b, by have := Finset.mem_range.mp hb; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hσ : σ.Nonempty := Finset.card_pos.mp (by rw [hσ_card]; omega)
  have hj_eq : d - σ.card + 1 = j := by rw [hσ_card]; omega
  let α : Fin d → ℝ := fun a ↦
    if σ.card = d then (d : ℝ)⁻¹
    else if a ∈ σ then 2 / (σ.card : ℝ)
    else -1 / ((d - σ.card : ℕ) : ℝ)
  have hα_pos : ∀ a ∈ σ, 0 < α a := fun a ha ↦ by
    dsimp only [α]
    split_ifs with hfull
    · positivity
    · have hs : 0 < (σ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hσ)
      positivity
  have hα_neg : ∀ a ∉ σ, α a < 0 := fun a ha ↦ by
    dsimp only [α]
    split_ifs with hfull
    · exfalso
      have hsub : σ = Finset.univ := Finset.eq_univ_of_card σ (by simpa using hfull)
      exact ha (hsub ▸ Finset.mem_univ a)
    · have hle : σ.card ≤ d := by simpa using Finset.card_le_univ σ
      have hpos : 0 < ((d - σ.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_neg_of_neg_of_pos (by norm_num) hpos
  have hα_ne : ∀ a : Fin d, α a ≠ 0 := fun a ↦ by
    by_cases ha : a ∈ σ
    · exact ne_of_gt (hα_pos a ha)
    · exact ne_of_lt (hα_neg a ha)
  have hα_sum : ∑ a : Fin d, α a = 1 := by
    dsimp only [α]
    split_ifs with hfull
    · have hd_ne : (d : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hd_ne]
    · rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin d))) (· ∈ σ)]
      have h1 : (Finset.univ : Finset (Fin d)).filter (· ∈ σ) = σ := by
        ext a; simp
      have h2 : ((Finset.univ : Finset (Fin d)).filter (· ∉ σ)).card = d - σ.card := by
        have hflt : (Finset.univ : Finset (Fin d)).filter (· ∉ σ) = Finset.univ \ σ := by
          ext a; simp
        rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ,
          Fintype.card_fin]
      have hs1 : ∑ a ∈ (Finset.univ : Finset (Fin d)).filter (· ∈ σ),
          (if a ∈ σ then (2 : ℝ) / (σ.card : ℝ) else -1 / ((d - σ.card : ℕ) : ℝ)) = 2 := by
        rw [h1]
        have hcon : ∑ a ∈ σ,
            (if a ∈ σ then (2 : ℝ) / (σ.card : ℝ) else -1 / ((d - σ.card : ℕ) : ℝ)) =
            ∑ _a ∈ σ, (2 : ℝ) / (σ.card : ℝ) :=
          Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ (h ha).elim
        rw [hcon, Finset.sum_const, nsmul_eq_mul]
        have hs_ne : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hσ).ne'
        field_simp [hs_ne]
      have hs2 : ∑ a ∈ (Finset.univ : Finset (Fin d)).filter (· ∉ σ),
          (if a ∈ σ then (2 : ℝ) / (σ.card : ℝ) else -1 / ((d - σ.card : ℕ) : ℝ)) = -1 := by
        have hcon : ∑ a ∈ (Finset.univ : Finset (Fin d)).filter (· ∉ σ),
            (if a ∈ σ then (2 : ℝ) / (σ.card : ℝ) else -1 / ((d - σ.card : ℕ) : ℝ)) =
            ∑ _a ∈ (Finset.univ : Finset (Fin d)).filter (· ∉ σ),
              -1 / ((d - σ.card : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun a ha ↦
            ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp ha).2 h).elim
        rw [hcon, Finset.sum_const, nsmul_eq_mul, h2]
        have hle : σ.card ≤ d := by simpa using Finset.card_le_univ σ
        have hne : ((d - σ.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      rw [hs1, hs2]
      norm_num
  let x0 : Fin d → ℝ := ∑ a : Fin d, α a • Q a
  have hx0 : x0 ∈ regionOfLabeledPoints Q σ :=
    (mem_regionOfLabeledPoints_iff Q σ x0).mpr ⟨α, hα_sum, hα_pos, hα_neg, rfl⟩
  have hx0_zero : x0 0 = 0 := by
    simp [x0, Q, Finset.sum_apply]
  let base : Fin n → Fin d → ℝ := fun i ↦
    if i = p0 then x0 else if h : i ∈ Set.range q then Q h.choose else 0
  have hbase_p0 : base p0 = x0 := by simp [base]
  have hbase_q : ∀ a : Fin d, base (q a) = Q a := fun a ↦ by
    have hne : q a ≠ p0 := fun h ↦ hp0 ⟨a, h⟩
    have hmem : q a ∈ Set.range q := ⟨a, rfl⟩
    simp only [base, hne, ↓reduceIte, hmem, ↓reduceDIte, q.injective hmem.choose_spec]
  have hS_ind : ∀ m ≤ n - (d + 1), ∃ S : Fin n → Fin d → ℝ,
      (∀ i : Fin n, i.1 ≤ d → S i = base i) ∧
      (∀ l : ℕ, ∀ hl : l < m, ∀ hln : d + 1 + l < n,
        (l < k → 0 < S ⟨d + 1 + l, hln⟩ 0) ∧
        (k ≤ l → S ⟨d + 1 + l, hln⟩ 0 < 0)) ∧
      (∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1),
        R' ≠ R → (∀ i ∈ R', i.1 ≤ d + m) →
        minorDet (pointLift S) R' hR' ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨base, fun _ _ ↦ rfl, fun l hl _ ↦ by omega, fun R' hR' hne hle ↦ ?_⟩
      have hsub : R' ⊆ R := fun i hi ↦ (hmem_R_iff i).mpr (by have := hle i hi; omega)
      exact (hne (Finset.eq_of_subset_of_card_le hsub (by rw [hR, hR']))).elim
    | @succ m ih =>
      intro hm_le
      obtain ⟨S, hS_base, hS_sign, hS_minor⟩ := ih (Nat.le_of_succ_le hm_le)
      let i0 : Fin n := ⟨d + 1 + m, by dsimp only [d] at *; omega⟩
      have hi0_not_R : i0 ∉ R := by
        rw [hmem_R_iff]
        dsimp only [i0]
        omega
      let Sub : Finset (Finset (Fin n)) := Finset.univ.filter fun R' : Finset (Fin n) ↦
        R'.card = d + 1 ∧ i0 ∈ R' ∧ ∀ i ∈ R', i.1 ≤ d + m + 1
      let P : MvPolynomial (Fin d) ℝ := ∏ R' ∈ Sub,
        if h : R'.card = d + 1 ∧ i0 ∈ R' then minorPolyPM (pointLift S) i0 R' h.1 h.2 else 1
      have hP : P ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro R' hR'_mem
        obtain ⟨hR', hi0_R', hR'_le⟩ := (Finset.mem_filter.mp hR'_mem).2
        have hh : R'.card = d + 1 ∧ i0 ∈ R' := ⟨hR', hi0_R'⟩
        rw [dite_eq_left hh]
        let T : Finset (Fin n) := R'.erase i0
        have hT_card : T.card = d := by
          rw [Finset.card_erase_of_mem hi0_R', hR']; omega
        have hT_le : ∀ i ∈ T, i.1 ≤ d + m := fun i hi ↦ by
          have hiR' := (Finset.mem_erase.mp hi).2
          have hine := (Finset.mem_erase.mp hi).1
          have h1 := hR'_le i hiR'
          have h2 : i.1 ≠ d + 1 + m := fun h ↦ hine (Fin.ext h)
          omega
        have hT_li : LinearIndependent ℝ (fun i : T ↦ pointLift S i.1) := by
          by_cases hTR : T ⊆ R
          · have hdiff_pos : 0 < (R \ T).card := by
              rw [Finset.card_sdiff_of_subset hTR, hR, hT_card]; omega
            obtain ⟨s, hs⟩ := Finset.card_pos.mp hdiff_pos
            have hsR : s ∈ R := (Finset.mem_sdiff.mp hs).1
            have hsT : s ∉ T := (Finset.mem_sdiff.mp hs).2
            have hT_eq : T = R.erase s := by
              have hsub : T ⊆ R.erase s := fun i hi ↦
                Finset.mem_erase.mpr ⟨fun h ↦ hsT (h ▸ hi), hTR hi⟩
              exact Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_erase_of_mem hsR, hR, hT_card]; omega)
            rw [Fintype.linearIndependent_iff]
            intro c hsum
            have hx0_lift : pointLift S p0 = ∑ a : Fin d, α a • pointLift Q a := by
              have hp0_le : p0.1 ≤ d := by rw [hp0_val]; exact Nat.zero_le d
              rw [pointLift_def]
              dsimp only
              rw [hS_base p0 hp0_le, hbase_p0]
              ext b
              refine Fin.cases ?_ (fun r ↦ ?_) b
              · simp [hα_sum]
              · simp [x0, Finset.sum_apply, smul_eq_mul]
            have hq_lift : ∀ a : Fin d, pointLift S (q a) = pointLift Q a := fun a ↦ by
              have hqa_le : (q a).1 ≤ d := by rw [hq_val]; exact Nat.succ_le_of_lt a.2
              rw [pointLift_def]
              dsimp only
              rw [hS_base (q a) hqa_le, hbase_q a, pointLift_def]
            rcases Finset.mem_insert.mp hsR with rfl | hs_img
            · have hq_mem : ∀ a : Fin d, q a ∈ T := fun a ↦
                hT_eq ▸ Finset.mem_erase.mpr ⟨fun h ↦ hp0 ⟨a, h⟩,
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ a))⟩
              have hsum' : ∑ a : Fin d, c ⟨q a, hq_mem a⟩ • pointLift Q a = 0 := by
                rw [← hsum]
                refine Finset.sum_bij (s := (Finset.univ : Finset (Fin d)))
                  (t := (Finset.univ : Finset T))
                  (fun a _ ↦ ⟨q a, hq_mem a⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a₁ _ a₂ _ h ↦ q.injective (congrArg Subtype.val h))
                  (fun i _ ↦ ?_)
                  (fun a _ ↦ by
                    change c ⟨q a, hq_mem a⟩ • pointLift Q a =
                      c ⟨q a, hq_mem a⟩ • pointLift S (q a)
                    rw [hq_lift a])
                have hi_mem : i.1 ∈ R.erase p0 := hT_eq ▸ i.2
                have hi_ne : i.1 ≠ p0 := (Finset.mem_erase.mp hi_mem).1
                rcases Finset.mem_insert.mp (Finset.mem_erase.mp hi_mem).2 with h0 | himg
                · exact (hi_ne h0).elim
                · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
                  exact ⟨a, Finset.mem_univ a, Subtype.ext ha⟩
              have hc_q := (Fintype.linearIndependent_iff.mp hQ) _ hsum'
              intro i
              have hi_mem : i.1 ∈ R.erase p0 := hT_eq ▸ i.2
              have hi_ne : i.1 ≠ p0 := (Finset.mem_erase.mp hi_mem).1
              rcases Finset.mem_insert.mp (Finset.mem_erase.mp hi_mem).2 with h0 | himg
              · exact (hi_ne h0).elim
              · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
                have hieq : i = ⟨q a, hq_mem a⟩ := Subtype.ext ha.symm
                rw [hieq]
                exact hc_q a
            · obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp hs_img
              have hp0_ne_qa0 : p0 ≠ q a0 := fun h ↦ hp0 ⟨a0, h.symm⟩
              have hp0_T : p0 ∈ T :=
                hT_eq ▸ Finset.mem_erase.mpr ⟨hp0_ne_qa0, Finset.mem_insert_self p0 _⟩
              have hqa_T : ∀ a : Fin d, a ≠ a0 → q a ∈ T := fun a ha ↦
                hT_eq ▸ Finset.mem_erase.mpr ⟨fun h ↦ ha (q.injective h),
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ a))⟩
              let coeffQ : Fin d → ℝ := fun a ↦
                if h : a = a0 then c ⟨p0, hp0_T⟩ * α a0
                else c ⟨p0, hp0_T⟩ * α a + c ⟨q a, hqa_T a h⟩
              let cRest : Fin d → Fin (d + 1) → ℝ := fun a ↦
                if h : a = a0 then 0 else c ⟨q a, hqa_T a h⟩ • pointLift S (q a)
              have hsum_Q : ∑ a : Fin d, coeffQ a • pointLift Q a = 0 := by
                have hsplit_T : ∑ i : T, c i • pointLift S i.1 =
                    c ⟨p0, hp0_T⟩ • pointLift S p0 + ∑ a ∈ Finset.univ.erase a0, cRest a := by
                  have hp0_eq : (⟨p0, hp0_T⟩ : T) ∈ (Finset.univ : Finset T) := Finset.mem_univ _
                  rw [← Finset.add_sum_erase Finset.univ (fun i : T ↦ c i • pointLift S i.1) hp0_eq]
                  congr 1
                  refine (Finset.sum_bij (s := Finset.univ.erase a0)
                    (fun a ha ↦ ⟨q a, hqa_T a (Finset.mem_erase.mp ha).1⟩)
                    (fun a ha ↦ Finset.mem_erase.mpr ⟨fun h ↦
                      hp0 ⟨a, congrArg Subtype.val h⟩, Finset.mem_univ _⟩)
                    (fun a₁ _ a₂ _ h ↦ q.injective (congrArg Subtype.val h))
                    (fun i hi ↦ ?_)
                    (fun a ha ↦ by
                      simp [cRest, (Finset.mem_erase.mp ha).1])).symm
                  have hi_ne_p0 : i.1 ≠ p0 := fun h ↦
                    (Finset.mem_erase.mp hi).1 (Subtype.ext h)
                  have hi_mem : i.1 ∈ R.erase (q a0) := hT_eq ▸ i.2
                  have hi_ne_qa0 : i.1 ≠ q a0 := (Finset.mem_erase.mp hi_mem).1
                  rcases Finset.mem_insert.mp (Finset.mem_erase.mp hi_mem).2 with h0 | himg
                  · exact (hi_ne_p0 h0).elim
                  · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
                    have ha_ne : a ≠ a0 := fun h ↦ hi_ne_qa0 (ha ▸ congrArg q h)
                    exact ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, Subtype.ext ha⟩
                rw [hsplit_T, hx0_lift, Finset.smul_sum] at hsum
                have hsum_Q' : ∑ a : Fin d, coeffQ a • pointLift Q a =
                    (∑ a : Fin d, c ⟨p0, hp0_T⟩ • (α a • pointLift Q a)) +
                      ∑ a ∈ Finset.univ.erase a0, cRest a := by
                  have hsplit_d : ∑ a : Fin d, coeffQ a • pointLift Q a =
                      coeffQ a0 • pointLift Q a0 +
                        ∑ a ∈ Finset.univ.erase a0, coeffQ a • pointLift Q a :=
                    (Finset.add_sum_erase Finset.univ (fun a ↦ coeffQ a • pointLift Q a)
                      (Finset.mem_univ a0)).symm
                  have hsplit_d2 : (∑ a : Fin d, c ⟨p0, hp0_T⟩ • (α a • pointLift Q a)) =
                      c ⟨p0, hp0_T⟩ • (α a0 • pointLift Q a0) +
                        ∑ a ∈ Finset.univ.erase a0, c ⟨p0, hp0_T⟩ • (α a • pointLift Q a) :=
                    (Finset.add_sum_erase Finset.univ
                      (fun a ↦ c ⟨p0, hp0_T⟩ • (α a • pointLift Q a))
                      (Finset.mem_univ a0)).symm
                  rw [hsplit_d, hsplit_d2]
                  have ha0_term : coeffQ a0 • pointLift Q a0 =
                      c ⟨p0, hp0_T⟩ • (α a0 • pointLift Q a0) := by
                    simp [coeffQ, smul_smul]
                  rw [ha0_term]
                  conv_rhs => rw [add_assoc]
                  congr 1
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun a ha ↦ ?_
                  have ha_ne : a ≠ a0 := (Finset.mem_erase.mp ha).1
                  simp only [coeffQ, cRest, ha_ne, ↓reduceDIte, hq_lift a, add_smul, smul_smul]
                exact hsum_Q'.trans hsum
              have hcoeffQ_zero := (Fintype.linearIndependent_iff.mp hQ) coeffQ hsum_Q
              have hcp0_zero : c ⟨p0, hp0_T⟩ = 0 := by
                have h0 := hcoeffQ_zero a0
                simp only [coeffQ, ↓reduceDIte, mul_eq_zero] at h0
                exact h0.resolve_right (hα_ne a0)
              intro i
              by_cases hip0 : i.1 = p0
              · have hieq : i = ⟨p0, hp0_T⟩ := Subtype.ext hip0
                exact hieq ▸ hcp0_zero
              · have hi_mem : i.1 ∈ R.erase (q a0) := hT_eq ▸ i.2
                have hi_ne_qa0 : i.1 ≠ q a0 := (Finset.mem_erase.mp hi_mem).1
                rcases Finset.mem_insert.mp (Finset.mem_erase.mp hi_mem).2 with h0 | himg
                · exact (hip0 h0).elim
                · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
                  have ha_ne : a ≠ a0 := fun h ↦ hi_ne_qa0 (ha ▸ congrArg q h)
                  have hca := hcoeffQ_zero a
                  simp only [coeffQ, ha_ne, ↓reduceDIte, hcp0_zero, zero_mul, zero_add] at hca
                  have hieq : i = ⟨q a, hqa_T a ha_ne⟩ := Subtype.ext ha.symm
                  exact hieq ▸ hca
          · have hm_pos : 1 ≤ m := by
              by_contra hm0
              have hmz : m = 0 := by omega
              apply hTR
              intro i hi
              rw [hmem_R_iff]
              have := hT_le i hi
              omega
            let Pref : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 ≤ d + m
            have hPref_card : Pref.card = d + 1 + m := by
              have hbij : Pref.card = (Finset.range (d + 1 + m)).card := by
                refine Finset.card_bij (fun i _ ↦ i.1)
                  (fun i hi ↦ Finset.mem_range.mpr (by
                    have := (Finset.mem_filter.mp hi).2
                    dsimp only [d] at this ⊢; omega))
                  (fun a _ b _ h ↦ Fin.ext h)
                  (fun b hb ↦ ⟨⟨b, by
                    have := Finset.mem_range.mp hb
                    dsimp only [d] at this; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      have := Finset.mem_range.mp hb
                      dsimp only [d] at this ⊢; omega⟩, rfl⟩)
              rw [hbij, Finset.card_range]
            have hT_sub_Pref : T ⊆ Pref := fun i hi ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT_le i hi⟩
            have hdiff_pos : 0 < (Pref \ T).card := by
              rw [Finset.card_sdiff_of_subset hT_sub_Pref, hPref_card, hT_card]; omega
            obtain ⟨i1, hi1⟩ := Finset.card_pos.mp hdiff_pos
            have hi1_Pref : i1 ∈ Pref := (Finset.mem_sdiff.mp hi1).1
            have hi1_T : i1 ∉ T := (Finset.mem_sdiff.mp hi1).2
            let R'' : Finset (Fin n) := insert i1 T
            have hR''_card : R''.card = d + 1 := by
              rw [Finset.card_insert_of_notMem hi1_T, hT_card]
            have hR''_ne : R'' ≠ R := fun h ↦
              hTR (h ▸ Finset.subset_insert i1 T)
            have hR''_le : ∀ i ∈ R'', i.1 ≤ d + m := fun i hi ↦ by
              rcases Finset.mem_insert.mp hi with rfl | hiT
              · exact (Finset.mem_filter.mp hi1_Pref).2
              · exact hT_le i hiT
            have hR''_det := hS_minor R'' hR''_card hR''_ne hR''_le
            have hR''_li :=
              linearIndependent_of_minorDet_ne_zero (pointLift S) R'' hR''_card hR''_det
            let f : T → R'' := fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩
            have hf_inj : Function.Injective f := fun a b h ↦ by
              have hval : a.1 = b.1 := congrArg (fun x : R'' ↦ x.1) h
              exact Subtype.ext hval
            exact hR''_li.comp f hf_inj
        let eT : Fin d ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
        have hT_li' : LinearIndependent ℝ (fun a : Fin d ↦ pointLift S (eT a).1) :=
          hT_li.comp eT eT.injective
        obtain ⟨y_test, hy_test⟩ := exists_cons_one_notMem_span hT_li'
        have hsnoc_li : LinearIndependent ℝ
            (Fin.snoc (fun a : Fin d ↦ pointLift S (eT a).1) (Fin.cons (1 : ℝ) y_test)) :=
          linearIndependent_snoc hT_li' hy_test
        let S_test := Function.update S i0 y_test
        have hR'_li : LinearIndependent ℝ (fun i : R' ↦ pointLift S_test i.1) := by
          let eR' : R' ≃ Fin (d + 1) :=
            { toFun := fun i ↦
                if h : i.1 = i0 then Fin.last d
                else (eT.symm ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩).castSucc
              invFun := Fin.lastCases ⟨i0, hi0_R'⟩
                (fun a ↦ ⟨(eT a).1, (Finset.mem_erase.mp (eT a).2).2⟩)
              left_inv := fun i ↦ by
                by_cases h : i.1 = i0
                · simp only [h, ↓reduceDIte, Fin.lastCases_last]
                  exact Subtype.ext h.symm
                · simp [h]
              right_inv := fun a ↦ by
                induction a using Fin.lastCases with
                | cast a =>
                  have ha_ne : (eT a).1 ≠ i0 := (Finset.mem_erase.mp (eT a).2).1
                  simp [ha_ne]
                | last => simp }
          have hsnoc_li' : LinearIndependent ℝ
              ((Fin.snoc (fun a : Fin d ↦ pointLift S (eT a).1)
                (Fin.cons (1 : ℝ) y_test)) ∘ eR') :=
            hsnoc_li.comp eR' eR'.injective
          convert hsnoc_li' using 1
          ext i j
          by_cases h : i.1 = i0
          · have hmap : eR' i = Fin.last d := by simp [eR', h]
            simp only [Function.comp_apply, hmap, Fin.snoc_last]
            rw [pointLift_def]
            simp [S_test, h]
          · have hmap : eR' i = (eT.symm ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩).castSucc := by
              simp [eR', h]
            simp only [Function.comp_apply, hmap, Fin.snoc_castSucc]
            have heT : (eT (eT.symm ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩)).1 = i.1 :=
              congrArg Subtype.val (eT.apply_symm_apply ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩)
            rw [heT, pointLift_def, pointLift_def]
            simp [S_test, h]
        have hR'_det : minorDet (pointLift S_test) R' hR' ≠ 0 :=
          minorDet_ne_zero_of_linearIndependent (pointLift S_test) R' hR' hR'_li
        intro hP0
        have hev := congrArg (MvPolynomial.eval y_test) hP0
        have hpt_eq : pointLift S_test = Function.update (pointLift S) i0 (Fin.cons 1 y_test) := by
          ext i j
          by_cases hi : i = i0
          · subst hi; rw [pointLift_def, Function.update_self]; simp [S_test]
          · simp [pointLift_def, S_test, hi]
        rw [eval_minorPolyPM, ← hpt_eq, map_zero] at hev
        exact hR'_det hev
      obtain ⟨y, hy_box, hy_P⟩ := exists_nonroot_in_box P hP
        (Fin.cons (if m < k then (1 : ℝ) else -2) (fun _ : Fin d' ↦ -1))
        (Fin.cons (if m < k then (2 : ℝ) else -1) (fun _ : Fin d' ↦ 1))
        (fun a ↦ Fin.cases (by split_ifs <;> norm_num) (fun _ ↦ by norm_num) a)
      let S' := Function.update S i0 y
      refine ⟨S', fun i hi ↦ ?_, fun l hl hln ↦ ?_, fun R' hR' hne hle ↦ ?_⟩
      · have hine : i ≠ i0 := fun h ↦ by simp [i0, h] at hi; omega
        dsimp only [S']
        rw [Function.update_of_ne hine, hS_base i hi]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | hmeq
        · have hine : (⟨d + 1 + l, hln⟩ : Fin n) ≠ i0 :=
            fun h ↦ by simp only [i0, Fin.ext_iff] at h; omega
          simpa [S', hine] using hS_sign l hlt hln
        · have heq : (⟨d + 1 + l, hln⟩ : Fin n) = i0 := Fin.ext (by simp [i0, hmeq])
          rw [heq]
          dsimp only [S']
          rw [Function.update_self]
          have hy0 := hy_box 0
          simp only [Fin.cons_zero] at hy0
          split_ifs at hy0 with hmk
          · exact ⟨fun _ ↦ by linarith, fun h ↦ by omega⟩
          · exact ⟨fun h ↦ by omega, fun _ ↦ by linarith⟩
      · by_cases hi0 : i0 ∈ R'
        · intro h0
          have hR'_mem : R' ∈ Sub := Finset.mem_filter.mpr ⟨Finset.mem_univ R', hR', hi0, hle⟩
          have hh : R'.card = d + 1 ∧ i0 ∈ R' := ⟨hR', hi0⟩
          have hpt_eq : pointLift S' = Function.update (pointLift S) i0 (Fin.cons 1 y) := by
            ext i j
            by_cases hi : i = i0
            · subst hi; rw [pointLift_def, Function.update_self]; simp [S']
            · simp [pointLift_def, S', hi]
          have hterm : MvPolynomial.eval y
              (if h : R'.card = d + 1 ∧ i0 ∈ R' then
                minorPolyPM (pointLift S) i0 R' h.1 h.2 else 1) = 0 := by
            rw [dite_eq_left hh, eval_minorPolyPM, ← hpt_eq, h0]
          have hfac : MvPolynomial.eval y P = 0 := by
            dsimp only [P]
            rw [map_prod]
            exact Finset.prod_eq_zero hR'_mem hterm
          exact hy_P hfac
        · have hle' : ∀ i ∈ R', i.1 ≤ d + m := fun i hi ↦ by
            have h1 := hle i hi
            have h2 : i ≠ i0 := fun h ↦ hi0 (h ▸ hi)
            have h3 : i.1 ≠ d + 1 + m := fun h ↦ h2 (Fin.ext h)
            omega
          have hpt_eq : pointLift S' = Function.update (pointLift S) i0 (Fin.cons 1 y) := by
            ext i j
            by_cases hi : i = i0
            · subst hi; rw [pointLift_def, Function.update_self]; simp [S']
            · simp [pointLift_def, S', hi]
          rw [hpt_eq, minorDet_update_of_notMem_pm (pointLift S) (Fin.cons 1 y) hR' hi0]
          exact hS_minor R' hR' hne hle'
  obtain ⟨S_full, hS_base, hS_sign, hS_minor⟩ := hS_ind (n - (d + 1)) (le_refl _)
  have hgen : ∀ (R' : Finset (Fin n)) (hR' : R'.card = d + 1),
      R' ≠ R → minorDet (pointLift (Function.update S_full p0 x0)) R' hR' ≠ 0 := by
    intro R' hR' hne
    have hupd : Function.update S_full p0 x0 = S_full := by
      rw [Function.update_eq_self_iff]
      rw [hS_base p0 (by simp [p0]), hbase_p0]
    rw [hupd]
    refine hS_minor R' hR' hne fun i _ ↦ ?_
    have hi_lt : i.1 < n := i.2
    omega
  have hS_q : S_full ∘ q = Q := by
    ext a b
    have hqa_le : (q a).1 ≤ d := by rw [hq_val]; exact Nat.succ_le_of_lt a.2
    rw [Function.comp_apply, hS_base (q a) hqa_le, hbase_q a]
  have hQ_full : LinearIndependent ℝ (pointLift (S_full ∘ q)) := by rwa [hS_q]
  have hx0_full : x0 ∈ regionOfLabeledPoints (S_full ∘ q) σ := by rwa [hS_q]
  obtain ⟨δ, hδ_pos, hobs⟩ := obs_point_mutation S_full q p0 hp0 hQ_full σ hσ hx0_full hgen
  let eval1 : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 1
      map_add' := fun u v ↦ rfl
      map_smul' := fun c v ↦ rfl }
  have hS_ker : Submodule.span ℝ (Set.range (pointLift Q)) = LinearMap.ker eval1 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro v ⟨a, rfl⟩
      simp [eval1, pointLift_def, Q]
    · have hker_fin : Module.finrank ℝ (LinearMap.ker eval1) + 1 = d + 1 := by
        have hrank := LinearMap.finrank_range_add_finrank_ker eval1
        have hrange : LinearMap.range eval1 = ⊤ := by
          rw [eq_top_iff]
          intro r _
          exact ⟨r • Pi.single 1 1, by simp [eval1]⟩
        rw [hrange, finrank_top, Module.finrank_self] at hrank
        have hdom : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
        omega
      rw [finrank_span_eq_card hQ, Fintype.card_fin]
      omega
  let cQ : ℝ := (Matrix.of (Fin.snoc (pointLift Q) (Pi.single 1 1))).det
  have hcQ_ne : cQ ≠ 0 := by
    have hnot : (Pi.single 1 (1 : ℝ) : Fin (d + 1) → ℝ) ∉
        Submodule.span ℝ (Set.range (pointLift Q)) := by
      rw [hS_ker]
      simp [eval1]
    exact det_ne_zero_of_linearIndependent _ (linearIndependent_snoc hQ hnot)
  have hhyp_formula : ∀ x : Fin d → ℝ, hyperplaneFun Q x = x 0 * cQ := fun x ↦ by
    have hsplit : Fin.cons (1 : ℝ) x =
        Fin.cons 1 (Function.update x 0 0) + x 0 • Pi.single 1 1 := by
      ext j
      refine Fin.cases ?_ (fun a ↦ ?_) j
      · simp
      · by_cases ha : a = 0
        · subst ha; simp
        · have hsne : a.succ ≠ (1 : Fin (d + 1)) := by
            intro heq; exact ha (Fin.succ_inj.mp heq)
          simp [Function.update, hsne]
    have hker_mem : Fin.cons (1 : ℝ) (Function.update x 0 0) ∈
        Submodule.span ℝ (Set.range (pointLift Q)) := by
      rw [hS_ker]
      simp [eval1]
    have hsnoc_update : ∀ w : Fin (d + 1) → ℝ,
        Matrix.of (Fin.snoc (pointLift Q) w) =
          (Matrix.of (Fin.snoc (pointLift Q) 0)).updateRow (Fin.last d) w := fun w ↦ by
      ext i j
      induction i using Fin.lastCases with
      | cast a =>
        rw [Matrix.updateRow_ne (Fin.castSucc_ne_last a)]
        simp [Matrix.of_apply]
      | last => rw [Matrix.of_apply, Fin.snoc_last, Matrix.updateRow_self]
    have hsnoc_zero : ∀ w ∈ Submodule.span ℝ (Set.range (pointLift Q)),
        (Matrix.of (Fin.snoc (pointLift Q) w)).det = 0 := fun w hw ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, rfl⟩ := hw
      have hupd_sum : (Matrix.of (Fin.snoc (pointLift Q) (∑ a : Fin d, c a • pointLift Q a))).det =
          ∑ a : Fin d, c a * (Matrix.of (Fin.snoc (pointLift Q) (pointLift Q a))).det := by
        rw [hsnoc_update (∑ a : Fin d, c a • pointLift Q a)]
        rw [det_updateRow_finset_sum_pm (Matrix.of (Fin.snoc (pointLift Q) 0)) (Fin.last d)
          Finset.univ (fun a ↦ c a • pointLift Q a)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.det_updateRow_smul, ← hsnoc_update (pointLift Q a)]
      rw [hupd_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hdet0 : (Matrix.of (Fin.snoc (pointLift Q) (pointLift Q a))).det = 0 :=
        Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last a) (by ext j; simp)
      rw [hdet0, mul_zero]
    have hdet0 := hsnoc_zero _ hker_mem
    have hsnoc_lin : (Matrix.of (Fin.snoc (pointLift Q)
        (Fin.cons 1 (Function.update x 0 0) + x 0 • Pi.single 1 1))).det =
        (Matrix.of (Fin.snoc (pointLift Q) (Fin.cons 1 (Function.update x 0 0)))).det +
          x 0 * (Matrix.of (Fin.snoc (pointLift Q) (Pi.single 1 1))).det := by
      rw [hsnoc_update, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        ← hsnoc_update (Fin.cons 1 (Function.update x 0 0)), ← hsnoc_update (Pi.single 1 1)]
    rw [hyperplaneFun_def, hsplit, hsnoc_lin, hdet0, zero_add]
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  let p_neg : Fin d → ℝ := Function.update x0 0 (-ε)
  let p_pos : Fin d → ℝ := Function.update x0 0 ε
  have hp_neg_box : ∀ a : Fin d, |p_neg a - x0 a| < δ := fun a ↦ by
    by_cases ha : a = 0
    · subst ha
      simp only [p_neg, Function.update_self, hx0_zero, sub_zero, abs_neg, abs_of_pos hε_pos]
      linarith [min_le_left (δ / 2) (1 / 2)]
    · simp [p_neg, ha, hδ_pos]
  have hp_pos_box : ∀ a : Fin d, |p_pos a - x0 a| < δ := fun a ↦ by
    by_cases ha : a = 0
    · subst ha
      simp only [p_pos, Function.update_self, hx0_zero, sub_zero, abs_of_pos hε_pos]
      linarith [min_le_left (δ / 2) (1 / 2)]
    · simp [p_pos, ha, hδ_pos]
  have hcross : hyperplaneFun (S_full ∘ q) p_neg * hyperplaneFun (S_full ∘ q) p_pos < 0 := by
    rw [hS_q, hhyp_formula p_neg, hhyp_formula p_pos]
    have hp_neg0 : p_neg 0 = -ε := by simp [p_neg]
    have hp_pos0 : p_pos 0 = ε := by simp [p_pos]
    rw [hp_neg0, hp_pos0]
    have h1 : (-ε * cQ) * (ε * cQ) = -(ε * ε) * (cQ * cQ) := by ring
    rw [h1]
    have hcQ_sq : 0 < cQ * cQ := mul_self_pos.mpr hcQ_ne
    have hε_sq : 0 < ε * ε := mul_pos hε_pos hε_pos
    nlinarith
  obtain ⟨hR', hsm, _, _, htype⟩ := hobs p_neg p_pos hp_neg_box hp_pos_box hcross
  have hk_eq : ((Finset.univ \ R).filter fun b ↦
      0 < hyperplaneFun (S_full ∘ q) p_pos * hyperplaneFun (S_full ∘ q) (S_full b)).card = k := by
    have hk_le : k ≤ n - (d' + 2) := hk
    have hflt_eq : ((Finset.univ \ R).filter fun b ↦
          0 < hyperplaneFun (S_full ∘ q) p_pos * hyperplaneFun (S_full ∘ q) (S_full b)) =
        (Finset.range k).image (fun l : ℕ ↦
          if hl : l < k then (⟨d' + 2 + l, by omega⟩ : Fin n) else ⟨0, by omega⟩) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      rw [hS_q, hhyp_formula p_pos, hhyp_formula (S_full b)]
      have hp_pos0 : p_pos 0 = ε := by simp [p_pos]
      rw [hp_pos0]
      have h1 : (ε * cQ) * (S_full b 0 * cQ) = (ε * S_full b 0) * (cQ * cQ) := by ring
      rw [h1]
      have hcQ_sq : 0 < cQ * cQ := mul_self_pos.mpr hcQ_ne
      constructor
      · rintro ⟨hbR, hprod⟩
        have hb_gt : d < b.1 := by
          by_contra hle
          push Not at hle
          exact hbR ((hmem_R_iff b).mpr hle)
        let l := b.1 - (d' + 2)
        have hl_lt : l < n - (d' + 2) := by
          have := b.2
          dsimp only [d] at hb_gt
          omega
        have hb_eq : b = ⟨d' + 2 + l, by omega⟩ := Fin.ext (by
          dsimp only [l, d] at hb_gt ⊢
          omega)
        have hSb_pos : 0 < S_full b 0 := by
          by_contra hle
          push Not at hle
          have hmul : ε * S_full b 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε_pos) hle
          nlinarith
        have hlk : l < k := by
          by_contra hkl
          push Not at hkl
          have hl_lt' : d + 1 + l < n := by dsimp only [d]; omega
          have hneg := (hS_sign l hl_lt hl_lt').2 hkl
          have hb_eq' : b = ⟨d + 1 + l, hl_lt'⟩ := Fin.ext (by
            dsimp only [d]
            simpa using congrArg Fin.val hb_eq)
          rw [← hb_eq'] at hneg
          linarith
        refine ⟨l, hlk, ?_⟩
        rw [dite_eq_left hlk]
        exact hb_eq.symm
      · rintro ⟨l, hlk, hbl⟩
        rw [dite_eq_left hlk] at hbl
        subst hbl
        have hl_lt : l < n - (d + 1) := by dsimp only [d]; omega
        have hl_lt' : d + 1 + l < n := by dsimp only [d]; omega
        refine ⟨?_, ?_⟩
        · rw [hmem_R_iff]; dsimp only [d]; omega
        · have hSb_pos := (hS_sign l hl_lt hl_lt').1 hlk
          have heq_idx : (⟨d' + 2 + l, by omega⟩ : Fin n) = ⟨d + 1 + l, hl_lt'⟩ := rfl
          rw [heq_idx]
          exact mul_pos (mul_pos hε_pos hSb_pos) hcQ_sq
    rw [hflt_eq, Finset.card_image_of_injOn (fun a ha b hb h ↦ by
      have ha' : a < k := Finset.mem_range.mp ha
      have hb' : b < k := Finset.mem_range.mp hb
      rw [dite_eq_left ha', dite_eq_left hb'] at h
      have hval : d' + 2 + a = d' + 2 + b := congrArg Fin.val h
      omega), Finset.card_range]
  rw [hj_eq, hk_eq] at htype
  refine ⟨pointLift (Function.update S_full p0 p_neg),
    pointLift (Function.update S_full p0 p_pos), R, hR', hsm, htype, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hdot1 : (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) ⬝ᵥ
        pointLift (Function.update S_full p0 p_neg) i = 1 := by
      rw [dotProduct_comm, dotProduct_single, mul_one, pointLift_zero]
    linarith
  · have hdot1 : (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) ⬝ᵥ
        pointLift (Function.update S_full p0 p_pos) i = 1 := by
      rw [dotProduct_comm, dotProduct_single, mul_one, pointLift_zero]
    linarith

/-- Stronger version of `lem:all-mutations`: for all `1 ≤ r ≤ n`, there exists a pointed
mutation chain `C : MutationChain V₀ W` (`C.AllPointed`) realizing every mutation type `(j, k)`
with `1 ≤ j ≤ r - 1` and `0 ≤ k ≤ n - r`. -/
theorem exists_pointed_mutationChain_allTypes {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (V₀ W : Fin n → Fin r → ℝ) (C : MutationChain V₀ W),
      C.AllPointed ∧
      ∀ j k : ℕ, 1 ≤ j → j ≤ r - 1 → 0 ≤ k → k ≤ n - r → C.HasMutationOfType j k := by
  have hinj : Function.Injective (fun i : Fin n ↦ (i : ℝ)) :=
    fun a b h ↦ Fin.ext (Nat.cast_injective h)
  rcases eq_or_lt_of_le hr with rfl | hr2
  · let V₀ : Fin n → Fin 1 → ℝ := cyclicConfig (r := 1) (fun i : Fin n ↦ (i : ℝ))
    have hV₀ : TauCeti.InGeneralPosition V₀ := inGeneralPosition_cyclicConfig 1 hinj
    refine ⟨V₀, V₀, .refl V₀ hV₀, ?_, fun j k hj1 hj0 _ _ ↦ by omega⟩
    rw [MutationChain.allPointed_refl, isPointed_def]
    exact ⟨fun _ ↦ 1, fun i ↦ by simp [V₀, cyclicConfig_apply, dotProduct]⟩
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨d, rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    have hr2' : 2 ≤ d' + 2 := by omega
    let e0 : Fin (d' + 2) → ℝ := Pi.single 0 1
    let V₀ : Fin n → Fin (d' + 2) → ℝ :=
      cyclicConfig (r := d' + 2) (fun i : Fin n ↦ (i : ℝ))
    have hV₀_gp : TauCeti.InGeneralPosition V₀ :=
      inGeneralPosition_cyclicConfig (d' + 2) hinj
    have hV₀_u : ∀ i : Fin n, 0 < e0 ⬝ᵥ V₀ i := fun i ↦ by
      have hdot1 : e0 ⬝ᵥ V₀ i = 1 := by
        rw [dotProduct_comm, dotProduct_single, mul_one]
        simp [V₀, cyclicConfig_apply]
      linarith
    have hlist : ∀ L : List (ℕ × ℕ),
        (∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ d' + 1 ∧ p.2 ≤ n - (d' + 2)) →
        ∃ (W : Fin n → Fin (d' + 2) → ℝ) (C : MutationChain V₀ W),
          C.AllInHalfspace e0 ∧ ∀ p ∈ L, C.HasMutationOfType p.1 p.2 := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨V₀, .refl V₀ hV₀_gp, (MutationChain.allInHalfspace_refl e0 V₀ hV₀_gp).mpr hV₀_u,
          fun _ hp ↦ (List.not_mem_nil hp).elim⟩
      | @cons p L' ih =>
        intro hL
        obtain ⟨W₁, C₁, hC₁_u, hC₁_types⟩ :=
          ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
        obtain ⟨hj1, hjd, hk⟩ := hL p List.mem_cons_self
        obtain ⟨V_s, W_s, R_s, hR_s, hmut_s, htype_s, hVs_u, hWs_u⟩ :=
          exists_pointed_singleMutation_of_type d' n p.1 p.2 hrn hj1 hjd hk
        have hmut_s' := (isSingleMutation_def _ _ _ _).mp hmut_s
        obtain ⟨C_bridge, hC_bridge_u⟩ := exists_halfspace_mutationChain hr2' hrn e0
          C₁.inGeneralPosition_right hmut_s'.1 hC₁_u.right hVs_u
        let C_step : MutationChain V_s W_s := .step hmut_s (.refl W_s hmut_s'.2.1)
        have hC_step_u : C_step.AllInHalfspace e0 :=
          (MutationChain.allInHalfspace_step e0 hmut_s _).mpr
            ⟨hVs_u, (MutationChain.allInHalfspace_refl e0 W_s hmut_s'.2.1).mpr hWs_u⟩
        refine ⟨W_s, concatChain C₁ (concatChain C_bridge C_step),
          concatChain_allInHalfspace hC₁_u (concatChain_allInHalfspace hC_bridge_u hC_step_u),
          fun q hq ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact concatChain_hasMutationOfType_right C₁
            (concatChain_hasMutationOfType_right C_bridge
              ((MutationChain.hasMutationOfType_step hmut_s _ _ _).mpr (Or.inl htype_s)))
        · exact concatChain_hasMutationOfType_left _ (hC₁_types q hq')
    let pairs : List (ℕ × ℕ) :=
      (List.range (d' + 1)).flatMap fun j0 ↦ (List.range (n - (d' + 2) + 1)).map fun k ↦ (j0 + 1, k)
    obtain ⟨W, C, hCu, hC_types⟩ := hlist pairs fun p hp ↦ by
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
      obtain ⟨j0, hj0, k, hk, rfl⟩ := hp
      omega
    refine ⟨V₀, W, C, hCu.allPointed, fun j k hj1 hjd _ hk ↦ ?_⟩
    apply hC_types (j, k)
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨j - 1, by omega, k, by omega, ?_⟩
    exact Prod.ext (by dsimp; omega) rfl

/-- **Lemma `lem:all-mutations`** (L747–754): for every `1 ≤ r ≤ n`, there exists a finite
pointed mutation chain `C : MutationChain V₀ W` (`C.AllPointed`) realizing every mutation type
`(j, k)` with `1 ≤ j ≤ (r - 1) / 2` and `0 ≤ k ≤ (n - r - 1) / 2`. -/
theorem lem_all_mutations {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (V₀ W : Fin n → Fin r → ℝ) (C : MutationChain V₀ W),
      C.AllPointed ∧
      ∀ j k : ℕ, 1 ≤ j → j ≤ (r - 1) / 2 → 0 ≤ k → k ≤ (n - r - 1) / 2 →
        C.HasMutationOfType j k := by
  obtain ⟨V₀, W, C, hpt, hall⟩ := exists_pointed_mutationChain_allTypes hr hrn
  exact ⟨V₀, W, C, hpt, fun j k hj1 hj2 hk1 hk2 ↦
    hall j k hj1 (le_trans hj2 (Nat.div_le_self _ 2)) hk1 (le_trans hk2 (by omega))⟩

private def MutationChain.chainLength {n r : ℕ} :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W → ℕ
  | _, _, .refl _ _ => 0
  | _, _, .step _ rest => rest.chainLength + 1

private def MutationChain.chainVertex {n r : ℕ} :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W → ℕ → (Fin n → Fin r → ℝ)
  | V, _, .refl _ _, _ => V
  | V, _, .step _ _, 0 => V
  | _, _, .step _ rest, t + 1 => rest.chainVertex t

private lemma MutationChain.chainVertex_zero {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (C : MutationChain V W) : C.chainVertex 0 = V := by
  cases C <;> rfl

private lemma MutationChain.chainVertex_chainLength {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (C : MutationChain V W) : C.chainVertex C.chainLength = W := by
  induction C with
  | refl _ _ => rfl
  | step _ rest ih => simpa [chainLength, chainVertex] using ih

private lemma MutationChain.chainVertex_isPointed {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (hpt : C.AllPointed) (t : ℕ) :
    IsPointed (C.chainVertex t) := by
  induction C generalizing t with
  | refl V hV =>
    exact (MutationChain.allPointed_refl V hV).mp hpt
  | step hmut rest ih =>
    cases t with
    | zero => exact ((MutationChain.allPointed_step hmut rest).mp hpt).1
    | succ t => exact ih ((MutationChain.allPointed_step hmut rest).mp hpt).2 t

private lemma MutationChain.chainVertex_step {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (C : MutationChain V W) {t : ℕ} (ht : t < C.chainLength) :
    ∃ (R : Finset (Fin n)) (hR : R.card = r),
      IsSingleMutation (C.chainVertex t) (C.chainVertex (t + 1)) R hR := by
  induction C generalizing t with
  | refl _ _ => exact (Nat.not_lt_zero t ht).elim
  | @step V U W R hR hmut rest ih =>
    cases t with
    | zero => exact ⟨R, hR, by simpa [chainVertex, chainVertex_zero] using hmut⟩
    | succ t => exact ih (by simpa [chainLength] using ht)

private lemma MutationChain.chainVertex_hasMutationOfType {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} {j k : ℕ} (h : C.HasMutationOfType j k) :
    ∃ t < C.chainLength, IsMutationOfType (C.chainVertex t) (C.chainVertex (t + 1)) j k := by
  induction C with
  | refl _ _ => exact h.elim
  | @step V U W R hR hmut rest ih =>
    rcases h with hstep | hrest
    · exact ⟨0, Nat.succ_pos _, by simpa [chainVertex, chainVertex_zero] using hstep⟩
    · obtain ⟨t, ht, htype⟩ := ih hrest
      exact ⟨t + 1, Nat.succ_lt_succ ht, htype⟩

/-- Sequence-indexed formulation of `lem:all-mutations` (L749–753): for `1 ≤ r ≤ n`, there exists a
sequence `V₀, V₁, ..., V_N` of pointed configurations in general position where consecutive
configurations differ by a single mutation and every type `(j, k)` with `1 ≤ j ≤ (r - 1) / 2` and
`0 ≤ k ≤ (n - r - 1) / 2` occurs at some step `t < N`. -/
theorem lem_all_mutations_seq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (N : ℕ) (V : ℕ → Fin n → Fin r → ℝ),
      (∀ t ≤ N, TauCeti.InGeneralPosition (V t) ∧ IsPointed (V t)) ∧
      (∀ t < N, ∃ (R : Finset (Fin n)) (hR : R.card = r),
        IsSingleMutation (V t) (V (t + 1)) R hR) ∧
      (∀ j k : ℕ, 1 ≤ j → j ≤ (r - 1) / 2 → 0 ≤ k → k ≤ (n - r - 1) / 2 →
        ∃ t < N, IsMutationOfType (V t) (V (t + 1)) j k) := by
  obtain ⟨V₀, W, C, hpt, hall⟩ := lem_all_mutations hr hrn
  refine ⟨C.chainLength, C.chainVertex, fun t ht ↦ ⟨?_, C.chainVertex_isPointed hpt t⟩,
    fun t ht ↦ C.chainVertex_step ht, fun j k hj1 hj2 hk1 hk2 ↦
      C.chainVertex_hasMutationOfType (hall j k hj1 hj2 hk1 hk2)⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [C.chainVertex_chainLength]
    exact C.inGeneralPosition_right
  · obtain ⟨_, _, hsm⟩ := C.chainVertex_step hlt
    exact ((isSingleMutation_def _ _ _ _).mp hsm).1

end AllMutationTypes

end Papers.arxiv_2504_07752
