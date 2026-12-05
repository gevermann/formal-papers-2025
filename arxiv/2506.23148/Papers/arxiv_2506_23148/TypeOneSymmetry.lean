module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.UniqueSwap
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

/-!
# Section 2 (Part 1): Type-`X^(1)` / `Y^(1)` Reduction, Symmetry Cases, and Ding Pairs

Formalizes the Section 2 reduction infrastructure and symmetry/unique-swap theorems of
Lv and Zhang (`arXiv:2506.23148`):

- First-entry standardized block decomposition (`firstSplitSigmaEquiv`) partitioning
  `Equiv.Perm (Fin (m + 1))` by `r = m - (π 0).val`, the `r`-subset `D` of positions above `π 0`,
  and the standardized permutations `σD` on `D` and `σC` on `Dᶜ`.
- Exact binomial-factorial decomposition of `polyT (m + 1) (liftShading baseX1 S)` and
  `cardT (m + 1) (liftShading baseX1 S)` in terms of `polyH` and `cardH`.
- **Lemma 2.1 (`reduction_lemma`)**: full two-way equivalence
  `IsJointlyEquidistributed123And132 (liftShading baseX1 S) ↔ IsJointlyEquidistributed12And21 S`
  and `SameJointDist` transfer for `baseX1` and `baseY1`.
- **Subsection 2.1 (Table 2)**: joint equidistribution of `shadingX1 1..16` and `shadingY1 1..16`
  via horizontal/vertical length-2 symmetry, together with the four 8-pair joint-distribution
  classes of Table 2.
- **Theorem 2.7 (`thm-pair-Ding-all`, Table 3)**: at-most-one occurrence bounds for `innerX1 19`
  and joint equidistribution plus shared joint distribution across all eight Ding pairs
  `shadingX1 19..22` and `shadingY1 19..22`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Equivalence-relation helpers for `SameJointDist` wrappers -/

theorem sameJointDistribution12And21_refl (S : Finset (ℕ × ℕ)) :
    SameJointDistribution12And21 S S :=
  (sameJointDistribution12And21_iff S S).mpr (SameJointDist.refl _ _)

theorem sameJointDistribution12And21_symm {S₁ S₂ : Finset (ℕ × ℕ)}
    (h : SameJointDistribution12And21 S₁ S₂) : SameJointDistribution12And21 S₂ S₁ :=
  (sameJointDistribution12And21_iff S₂ S₁).mpr ((sameJointDistribution12And21_iff S₁ S₂).mp h).symm

theorem sameJointDistribution12And21_trans {S₁ S₂ S₃ : Finset (ℕ × ℕ)}
    (h1 : SameJointDistribution12And21 S₁ S₂) (h2 : SameJointDistribution12And21 S₂ S₃) :
    SameJointDistribution12And21 S₁ S₃ :=
  (sameJointDistribution12And21_iff S₁ S₃).mpr
    (((sameJointDistribution12And21_iff S₁ S₂).mp h1).trans
      ((sameJointDistribution12And21_iff S₂ S₃).mp h2))

theorem sameJointDistribution123And132_refl (R : Finset (ℕ × ℕ)) :
    SameJointDistribution123And132 R R :=
  (sameJointDistribution123And132_iff R R).mpr (SameJointDist.refl _ _)

theorem sameJointDistribution123And132_symm {R₁ R₂ : Finset (ℕ × ℕ)}
    (h : SameJointDistribution123And132 R₁ R₂) : SameJointDistribution123And132 R₂ R₁ :=
  (sameJointDistribution123And132_iff R₂ R₁).mpr
    ((sameJointDistribution123And132_iff R₁ R₂).mp h).symm

theorem sameJointDistribution123And132_trans {R₁ R₂ R₃ : Finset (ℕ × ℕ)}
    (h1 : SameJointDistribution123And132 R₁ R₂) (h2 : SameJointDistribution123And132 R₂ R₃) :
    SameJointDistribution123And132 R₁ R₃ :=
  (sameJointDistribution123And132_iff R₁ R₃).mpr
    (((sameJointDistribution123And132_iff R₁ R₂).mp h1).trans
      ((sameJointDistribution123And132_iff R₂ R₃).mp h2))

/-! ### Standardized first-entry split of `Equiv.Perm (Fin (m + 1))` -/

/-- Type of `r`-element subsets of `Fin m`, indexing positions `j.succ` with `π j.succ > π 0`. -/
abbrev UpperPosSubsets (m r : ℕ) : Type :=
  ↥((Finset.univ : Finset (Fin m)).powersetCard r)

theorem card_upperPosSubsets {m r : ℕ} (D : UpperPosSubsets m r) : D.1.card = r :=
  (Finset.mem_powersetCard.mp D.2).2

theorem card_compl_upperPosSubsets {m r : ℕ} (D : UpperPosSubsets m r) :
    (D.1ᶜ : Finset (Fin m)).card = m - r := by
  rw [Finset.card_compl, Fintype.card_fin, card_upperPosSubsets]

private def domPartEquiv {m r : ℕ} (D : UpperPosSubsets m r) :
    Fin r ⊕ Fin (m - r) ≃ Fin m where
  toFun
    | Sum.inl b => D.1.orderEmbOfFin (card_upperPosSubsets D) b
    | Sum.inr a => (D.1ᶜ).orderEmbOfFin (card_compl_upperPosSubsets D) a
  invFun j :=
    if hj : j ∈ D.1 then Sum.inl ((D.1.orderIsoOfFin (card_upperPosSubsets D)).symm ⟨j, hj⟩)
    else Sum.inr (((D.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D)).symm
      ⟨j, Finset.mem_compl.mpr hj⟩)
  left_inv x := by
    cases x with
    | inl b =>
      have hb := Finset.orderEmbOfFin_mem D.1 (card_upperPosSubsets D) b
      simp only [hb, ↓reduceDIte]; congr 1
      have heq : (⟨D.1.orderEmbOfFin (card_upperPosSubsets D) b, hb⟩ : ↥D.1) =
          D.1.orderIsoOfFin (card_upperPosSubsets D) b := by ext; simp
      rw [heq, OrderIso.symm_apply_apply]
    | inr a =>
      have hmemc := Finset.orderEmbOfFin_mem (D.1ᶜ) (card_compl_upperPosSubsets D) a
      simp only [Finset.mem_compl.mp hmemc, ↓reduceDIte]; congr 1
      have heq : (⟨(D.1ᶜ).orderEmbOfFin (card_compl_upperPosSubsets D) a, hmemc⟩ : ↥(D.1ᶜ)) =
          (D.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D) a := by ext; simp
      rw [heq, OrderIso.symm_apply_apply]
  right_inv j := by
    by_cases hj : j ∈ D.1 <;>
      simp only [hj, ↓reduceDIte, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private def domSplitEquiv {m r : ℕ} (D : UpperPosSubsets m r) :
    Option (Fin r ⊕ Fin (m - r)) ≃ Fin (m + 1) :=
  (Equiv.optionCongr (domPartEquiv D)).trans (finSuccEquiv m).symm

private def codSplitEquiv {m r : ℕ} (hr : r ≤ m) :
    Option (Fin r ⊕ Fin (m - r)) ≃ Fin (m + 1) where
  toFun
    | none => ⟨m - r, by omega⟩
    | some (Sum.inl b) => ⟨m - r + 1 + b.val, by omega⟩
    | some (Sum.inr a) => ⟨a.val, by omega⟩
  invFun y :=
    if hlt : y.val < m - r then some (Sum.inr ⟨y.val, hlt⟩)
    else if _ : y.val = m - r then none
    else some (Sum.inl ⟨y.val - (m - r + 1), by omega⟩)
  left_inv x := by
    rcases x with _ | (b | a)
    · simp only [lt_irrefl (m - r), ↓reduceDIte]
    · have h1 : ¬ (m - r + 1 + b.val < m - r) := by omega
      have h2 : ¬ (m - r + 1 + b.val = m - r) := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega
    · simp only [a.isLt, ↓reduceDIte]
  right_inv y := by
    by_cases hlt : y.val < m - r
    · simp only [hlt, ↓reduceDIte]
    · by_cases heq : y.val = m - r
      · simp only [heq, lt_irrefl (m - r), ↓reduceDIte]; ext; exact heq.symm
      · simp only [hlt, heq, ↓reduceDIte]; ext; dsimp; omega

/-- Assembles `π : Equiv.Perm (Fin (m + 1))` with `(π 0).val = m - r`, upper-value positions `D`
permuted according to `σD`, and lower-value positions `Dᶜ` permuted according to `σC`. -/
def buildFirstSplit {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) : Equiv.Perm (Fin (m + 1)) :=
  (domSplitEquiv D).symm.trans
    ((Equiv.optionCongr (Equiv.Perm.sumCongr σD σC)).trans (codSplitEquiv hr))

/-- Order-preserving index embedding of upper positions `D` into `Fin (m + 1)`. -/
def upperPosEmb {m r : ℕ} (D : UpperPosSubsets m r) (b : Fin r) : Fin (m + 1) :=
  (D.1.orderEmbOfFin (card_upperPosSubsets D) b).succ

/-- Order-preserving index embedding of lower positions `Dᶜ` into `Fin (m + 1)`. -/
def lowerPosEmb {m r : ℕ} (D : UpperPosSubsets m r) (a : Fin (m - r)) : Fin (m + 1) :=
  ((D.1ᶜ).orderEmbOfFin (card_compl_upperPosSubsets D) a).succ

theorem buildFirstSplit_zero {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) :
    buildFirstSplit hr D σD σC 0 = ⟨m - r, by omega⟩ := by
  change codSplitEquiv hr (Equiv.optionCongr (σD.sumCongr σC) ((domPartEquiv D).optionCongr.symm
    (finSuccEquiv m 0))) = _
  rw [finSuccEquiv_zero]; rfl

theorem buildFirstSplit_succ_of_mem {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) {j : Fin m} (hj : j ∈ D.1) :
    buildFirstSplit hr D σD σC j.succ =
      ⟨m - r + 1 + (σD ((D.1.orderIsoOfFin (card_upperPosSubsets D)).symm ⟨j, hj⟩)).val,
        by omega⟩ := by
  change codSplitEquiv hr (Equiv.optionCongr (σD.sumCongr σC) ((domPartEquiv D).optionCongr.symm
    (finSuccEquiv m j.succ))) = _
  rw [finSuccEquiv_succ]
  change codSplitEquiv hr (some ((σD.sumCongr σC) ((domPartEquiv D).symm j))) = _
  simp only [domPartEquiv, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]; rfl

theorem buildFirstSplit_succ_of_notMem {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) {j : Fin m} (hj : j ∉ D.1) :
    buildFirstSplit hr D σD σC j.succ =
      ⟨(σC (((D.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D)).symm
        ⟨j, Finset.mem_compl.mpr hj⟩)).val, by omega⟩ := by
  change codSplitEquiv hr (Equiv.optionCongr (σD.sumCongr σC) ((domPartEquiv D).optionCongr.symm
    (finSuccEquiv m j.succ))) = _
  rw [finSuccEquiv_succ]
  change codSplitEquiv hr (some ((σD.sumCongr σC) ((domPartEquiv D).symm j))) = _
  simp only [domPartEquiv, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]; rfl

theorem buildFirstSplit_upperPosEmb {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) (b : Fin r) :
    buildFirstSplit hr D σD σC (upperPosEmb D b) = ⟨m - r + 1 + (σD b).val, by omega⟩ := by
  unfold upperPosEmb
  have hmem := Finset.orderEmbOfFin_mem D.1 (card_upperPosSubsets D) b
  rw [buildFirstSplit_succ_of_mem hr D σD σC hmem]
  have heq : (⟨D.1.orderEmbOfFin (card_upperPosSubsets D) b, hmem⟩ : ↥D.1) =
      D.1.orderIsoOfFin (card_upperPosSubsets D) b := by ext; simp
  congr 1; simp [heq]

theorem buildFirstSplit_lowerPosEmb {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) (a : Fin (m - r)) :
    buildFirstSplit hr D σD σC (lowerPosEmb D a) = ⟨(σC a).val, by omega⟩ := by
  unfold lowerPosEmb
  have hmemc := Finset.orderEmbOfFin_mem (D.1ᶜ) (card_compl_upperPosSubsets D) a
  rw [buildFirstSplit_succ_of_notMem hr D σD σC (Finset.mem_compl.mp hmemc)]
  have heq : (⟨(D.1ᶜ).orderEmbOfFin (card_compl_upperPosSubsets D) a, hmemc⟩ : ↥(D.1ᶜ)) =
      (D.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D) a := by ext; simp
  congr 1; simp [heq]

theorem upperPosEmb_pos {m r : ℕ} (D : UpperPosSubsets m r) (b : Fin r) :
    0 < upperPosEmb D b := Fin.succ_pos _

theorem lowerPosEmb_pos {m r : ℕ} (D : UpperPosSubsets m r) (a : Fin (m - r)) :
    0 < lowerPosEmb D a := Fin.succ_pos _

theorem upperPosEmb_injective {m r : ℕ} (D : UpperPosSubsets m r) :
    Function.Injective (upperPosEmb D) :=
  (Fin.succ_injective m).comp (D.1.orderEmbOfFin (card_upperPosSubsets D)).injective

theorem lowerPosEmb_injective {m r : ℕ} (D : UpperPosSubsets m r) :
    Function.Injective (lowerPosEmb D) :=
  (Fin.succ_injective m).comp ((D.1ᶜ).orderEmbOfFin (card_compl_upperPosSubsets D)).injective

theorem upperPosEmb_lt_iff {m r : ℕ} (D : UpperPosSubsets m r) (b₁ b₂ : Fin r) :
    upperPosEmb D b₁ < upperPosEmb D b₂ ↔ b₁ < b₂ := by simp [upperPosEmb]

theorem lowerPosEmb_lt_iff {m r : ℕ} (D : UpperPosSubsets m r) (a₁ a₂ : Fin (m - r)) :
    lowerPosEmb D a₁ < lowerPosEmb D a₂ ↔ a₁ < a₂ := by simp [lowerPosEmb]

theorem upperPosEmb_ne_lowerPosEmb {m r : ℕ} (D : UpperPosSubsets m r) (b : Fin r)
    (a : Fin (m - r)) : upperPosEmb D b ≠ lowerPosEmb D a := fun h ↦
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (D.1ᶜ) (card_compl_upperPosSubsets D) a)
    ((Fin.succ_injective _ h) ▸ Finset.orderEmbOfFin_mem D.1 (card_upperPosSubsets D) b)

theorem eq_zero_or_upper_or_lower {m r : ℕ} (D : UpperPosSubsets m r) (t : Fin (m + 1)) :
    t = 0 ∨ (∃ b : Fin r, t = upperPosEmb D b) ∨ (∃ a : Fin (m - r), t = lowerPosEmb D a) := by
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · by_cases hj : j ∈ D.1
    · refine Or.inr (Or.inl ⟨(D.1.orderIsoOfFin (card_upperPosSubsets D)).symm ⟨j, hj⟩, ?_⟩)
      unfold upperPosEmb; rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    · refine Or.inr (Or.inr ⟨((D.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D)).symm
        ⟨j, Finset.mem_compl.mpr hj⟩, ?_⟩)
      unfold lowerPosEmb; rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private lemma buildFirstSplit_bijective (m : ℕ) :
    Function.Bijective
      (fun x : Σ r : Fin (m + 1),
          UpperPosSubsets m r.val × Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (m - r.val)) ↦
        buildFirstSplit (Nat.lt_succ_iff.mp x.1.isLt) x.2.1 x.2.2.1 x.2.2.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨r₁, D₁, σD₁, σC₁⟩ ⟨r₂, D₂, σD₂, σC₂⟩ h
    have hr1 : r₁.val ≤ m := Nat.lt_succ_iff.mp r₁.isLt
    have hr2 : r₂.val ≤ m := Nat.lt_succ_iff.mp r₂.isLt
    have h0 : (buildFirstSplit hr1 D₁ σD₁ σC₁ 0).val = (buildFirstSplit hr2 D₂ σD₂ σC₂ 0).val :=
      congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ (π 0).val) h
    simp only [buildFirstSplit_zero] at h0
    have hreq : r₁ = r₂ := Fin.ext (by omega)
    subst hreq
    have hDeq : D₁ = D₂ := by
      apply Subtype.ext; ext j
      have hj : (buildFirstSplit hr1 D₁ σD₁ σC₁ j.succ).val =
          (buildFirstSplit hr1 D₂ σD₂ σC₂ j.succ).val :=
        congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ (π j.succ).val) h
      constructor <;> intro hmem <;> by_contra hnot
      · rw [buildFirstSplit_succ_of_mem hr1 D₁ σD₁ σC₁ hmem,
          buildFirstSplit_succ_of_notMem hr1 D₂ σD₂ σC₂ hnot] at hj
        dsimp only at hj
        have := (σC₂ (((D₂.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D₂)).symm
          ⟨j, Finset.mem_compl.mpr hnot⟩)).isLt
        omega
      · rw [buildFirstSplit_succ_of_notMem hr1 D₁ σD₁ σC₁ hnot,
          buildFirstSplit_succ_of_mem hr1 D₂ σD₂ σC₂ hmem] at hj
        dsimp only at hj
        have := (σC₁ (((D₁.1ᶜ).orderIsoOfFin (card_compl_upperPosSubsets D₁)).symm
          ⟨j, Finset.mem_compl.mpr hnot⟩)).isLt
        omega
    subst hDeq
    have hσD : σD₁ = σD₂ := by
      ext b
      have hb : (buildFirstSplit hr1 D₁ σD₁ σC₁ (upperPosEmb D₁ b)).val =
          (buildFirstSplit hr1 D₁ σD₂ σC₂ (upperPosEmb D₁ b)).val :=
        congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ (π (upperPosEmb D₁ b)).val) h
      rw [buildFirstSplit_upperPosEmb, buildFirstSplit_upperPosEmb] at hb
      dsimp only at hb; omega
    have hσC : σC₁ = σC₂ := by
      ext a
      have ha : (buildFirstSplit hr1 D₁ σD₁ σC₁ (lowerPosEmb D₁ a)).val =
          (buildFirstSplit hr1 D₁ σD₂ σC₂ (lowerPosEmb D₁ a)).val :=
        congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ (π (lowerPosEmb D₁ a)).val) h
      rw [buildFirstSplit_lowerPosEmb, buildFirstSplit_lowerPosEmb] at ha
      exact ha
    subst hσD; subst hσC; rfl
  · rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin]
    have hterm : ∀ r : Fin (m + 1),
        Fintype.card (UpperPosSubsets m r.val × Equiv.Perm (Fin r.val) ×
          Equiv.Perm (Fin (m - r.val))) = m.factorial := fun r ↦ by
      dsimp only [UpperPosSubsets]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp r.isLt)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.factorial_succ]

/-- Canonical bijection between `Equiv.Perm (Fin (m + 1))` and tuples `(r, D, σD, σC)`. -/
noncomputable def firstSplitSigmaEquiv (m : ℕ) :
    (Σ r : Fin (m + 1),
      UpperPosSubsets m r.val × Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (m - r.val))) ≃
      Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective _ (buildFirstSplit_bijective m)

theorem firstSplitSigmaEquiv_apply {m : ℕ}
    (x : Σ r : Fin (m + 1),
      UpperPosSubsets m r.val × Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (m - r.val))) :
    firstSplitSigmaEquiv m x =
      buildFirstSplit (Nat.lt_succ_iff.mp x.1.isLt) x.2.1 x.2.2.1 x.2.2.2 := by rfl

/-! ### Exact occurrence correspondence and polynomial/count expansion for `baseX1` -/

theorem eq_zero_of_isOcc123_liftShading_baseX1 {m : ℕ} {S : Finset (ℕ × ℕ)}
    {π : Equiv.Perm (Fin (m + 1))} {i u v : Fin (m + 1)}
    (h : IsOcc123 (liftShading baseX1 S) π i u v) : i = 0 := by
  by_contra hi0
  rcases (isOcc123_def _ _ _ _ _).mp h with ⟨hiu, huv, _, _, hno⟩
  have h0i : (0 : Fin (m + 1)) < i := Fin.pos_of_ne_zero hi0
  have hfst : (boxCoord {i, u, v} π 0).1 = 0 := by
    rw [boxCoord_def, card_triple_lt hiu huv]; simp [h0i.le]
  have hsnd : (boxCoord {i, u, v} π 0).2 ≤ 3 :=
    (boxCoord_snd_le_card {i, u, v} π 0).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
  apply hno 0 (fun h ↦ hi0 h.symm) (ne_of_lt (h0i.trans hiu))
    (ne_of_lt ((h0i.trans hiu).trans huv))
  rw [mem_liftShading]; left
  rcases hbox : boxCoord {i, u, v} π 0 with ⟨x, y⟩
  rw [hbox] at hfst hsnd; dsimp at hfst hsnd; subst hfst; simp [baseX1_def]; omega

theorem eq_zero_of_isOcc132_liftShading_baseX1 {m : ℕ} {S : Finset (ℕ × ℕ)}
    {π : Equiv.Perm (Fin (m + 1))} {i u v : Fin (m + 1)}
    (h : IsOcc132 (liftShading baseX1 S) π i u v) : i = 0 :=
  eq_zero_of_isOcc123_liftShading_baseX1
    ((isOcc123_mul_swap_iff (liftShading baseX1 S) π i u v).mpr h)

private lemma boxCoord_buildFirstSplit_upper {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r)))
    {u' v' t' : Fin r} (huv : u' < v') :
    boxCoord {0, upperPosEmb D u', upperPosEmb D v'} (buildFirstSplit hr D σD σC)
        (upperPosEmb D t') =
      ((boxCoord {u', v'} σD t').1 + 1, (boxCoord {u', v'} σD t').2 + 1) := by
  let π := buildFirstSplit hr D σD σC
  have h0u := upperPosEmb_pos D u'
  have huv' := (upperPosEmb_lt_iff D u' v').mpr huv
  have hπ0 : (π 0).val = m - r := by simp [π, buildFirstSplit_zero]
  have hπ : ∀ w : Fin r, (π (upperPosEmb D w)).val = m - r + 1 + (σD w).val := fun w ↦ by
    simp [π, buildFirstSplit_upperPosEmb]
  have hπmin : π 0 < min (π (upperPosEmb D u')) (π (upperPosEmb D v')) := by
    rw [lt_min_iff, Fin.lt_def, Fin.lt_def, hπ0, hπ u', hπ v']; omega
  rw [boxCoord_triple π h0u huv' hπmin, boxCoord_pair σD huv]
  have ht0 : ¬ (upperPosEmb D t' ≤ 0) := not_le_of_gt (upperPosEmb_pos D t')
  have hπt0 : ¬ (π (upperPosEmb D t') ≤ π 0) := by rw [Fin.le_def, hπ t', hπ0]; omega
  have htu : (upperPosEmb D t' ≤ upperPosEmb D u') ↔ (t' ≤ u') := by simp [upperPosEmb]
  have htv : (upperPosEmb D t' ≤ upperPosEmb D v') ↔ (t' ≤ v') := by simp [upperPosEmb]
  have hmin : (π (upperPosEmb D t') ≤ min (π (upperPosEmb D u')) (π (upperPosEmb D v'))) ↔
      (σD t' ≤ min (σD u') (σD v')) := by
    rw [le_min_iff, le_min_iff, Fin.le_def, Fin.le_def, Fin.le_def, Fin.le_def,
      hπ t', hπ u', hπ v']; omega
  have hmax : (π (upperPosEmb D t') ≤ max (π (upperPosEmb D u')) (π (upperPosEmb D v'))) ↔
      (σD t' ≤ max (σD u') (σD v')) := by
    rw [le_max_iff, le_max_iff, Fin.le_def, Fin.le_def, Fin.le_def, Fin.le_def,
      hπ t', hπ u', hπ v']; omega
  simp only [ht0, hπt0, ↓reduceIte, htu, htv, hmin, hmax]
  ext <;> dsimp <;> split_ifs <;> rfl

private lemma isOcc123_buildFirstSplit_iff {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) (S : Finset (ℕ × ℕ))
    (u' v' : Fin r) :
    IsOcc123 (liftShading baseX1 S) (buildFirstSplit hr D σD σC)
        0 (upperPosEmb D u') (upperPosEmb D v') ↔ IsOcc12 S σD u' v' := by
  rw [isOcc123_def, isOcc12_def]
  have h0u := upperPosEmb_pos D u'
  have huv_iff := upperPosEmb_lt_iff D u' v'
  have hπ0u : buildFirstSplit hr D σD σC 0 < buildFirstSplit hr D σD σC (upperPosEmb D u') := by
    rw [Fin.lt_def, buildFirstSplit_zero, buildFirstSplit_upperPosEmb]; dsimp; omega
  have hπuv_iff : buildFirstSplit hr D σD σC (upperPosEmb D u') <
      buildFirstSplit hr D σD σC (upperPosEmb D v') ↔ σD u' < σD v' := by
    rw [Fin.lt_def, Fin.lt_def, buildFirstSplit_upperPosEmb, buildFirstSplit_upperPosEmb]
    dsimp; omega
  simp only [h0u, true_and, huv_iff, hπ0u, hπuv_iff]
  refine and_congr_right fun huv ↦ and_congr_right fun hσuv ↦ ⟨fun hno t' ht'u ht'v hmem ↦ ?_,
    fun hno t ht0 htu htv ↦ ?_⟩
  · apply hno (upperPosEmb D t') (ne_of_gt (upperPosEmb_pos D t'))
      (fun h ↦ ht'u (upperPosEmb_injective D h)) (fun h ↦ ht'v (upperPosEmb_injective D h))
    rw [boxCoord_buildFirstSplit_upper hr D σD σC huv]
    simpa [mem_liftShading, baseX1_def] using hmem
  · rcases eq_zero_or_upper_or_lower D t with rfl | ⟨t', rfl⟩ | ⟨a, rfl⟩
    · exact absurd rfl ht0
    · rw [boxCoord_buildFirstSplit_upper hr D σD σC huv]
      simpa [mem_liftShading, baseX1_def] using
        hno t' (fun h ↦ htu (h ▸ rfl)) (fun h ↦ htv (h ▸ rfl))
    · have hπmin := lt_min hπ0u (hπ0u.trans (hπuv_iff.mpr hσuv))
      have hπa : buildFirstSplit hr D σD σC (lowerPosEmb D a) ≤
          buildFirstSplit hr D σD σC 0 := by
        rw [Fin.le_def, buildFirstSplit_lowerPosEmb, buildFirstSplit_zero]
        exact le_of_lt (σC a).isLt
      have ha0 : ¬ (lowerPosEmb D a ≤ 0) := not_le_of_gt (lowerPosEmb_pos D a)
      rw [boxCoord_triple (buildFirstSplit hr D σD σC) h0u (huv_iff.mpr huv) hπmin]
      simp only [ha0, hπa, ↓reduceIte, mem_liftShading]
      rintro (hB | ⟨_, hy, _⟩)
      · split_ifs at hB <;> simp [baseX1_def] at hB
      · omega

private lemma isOcc132_buildFirstSplit_iff {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) (S : Finset (ℕ × ℕ))
    (u' v' : Fin r) :
    IsOcc132 (liftShading baseX1 S) (buildFirstSplit hr D σD σC)
        0 (upperPosEmb D u') (upperPosEmb D v') ↔ IsOcc21 S σD u' v' := by
  rw [← isOcc123_mul_swap_iff, ← isOcc12_mul_swap_iff]
  have hswap : buildFirstSplit hr D σD σC * Equiv.swap (upperPosEmb D u') (upperPosEmb D v') =
      buildFirstSplit hr D (σD * Equiv.swap u' v') σC := by
    ext t
    rcases eq_zero_or_upper_or_lower D t with rfl | ⟨t', rfl⟩ | ⟨a, rfl⟩
    · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (ne_of_lt (upperPosEmb_pos D u')) (ne_of_lt (upperPosEmb_pos D v')), buildFirstSplit_zero]
    · by_cases htu : t' = u'
      · subst htu; simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, buildFirstSplit_upperPosEmb]
      · by_cases htv : t' = v'
        · subst htv
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, buildFirstSplit_upperPosEmb]
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ htu (upperPosEmb_injective D h)) (fun h ↦ htv (upperPosEmb_injective D h)),
            Equiv.swap_apply_of_ne_of_ne htu htv, buildFirstSplit_upperPosEmb]
    · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (upperPosEmb_ne_lowerPosEmb D u' a).symm (upperPosEmb_ne_lowerPosEmb D v' a).symm,
        buildFirstSplit_lowerPosEmb]
  rw [hswap, isOcc123_buildFirstSplit_iff]

private lemma exists_upperPosEmb_of_gt_zero {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) {w : Fin (m + 1)}
    (hw : buildFirstSplit hr D σD σC 0 < buildFirstSplit hr D σD σC w) :
    ∃ w' : Fin r, w = upperPosEmb D w' := by
  rcases eq_zero_or_upper_or_lower D w with rfl | hw' | ⟨a, rfl⟩
  · exact absurd hw (lt_irrefl _)
  · exact hw'
  · rw [Fin.lt_def, buildFirstSplit_zero, buildFirstSplit_lowerPosEmb] at hw
    exact absurd hw (not_lt.mpr (le_of_lt (σC a).isLt))

theorem meshOccCount_pat123_buildFirstSplit {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) (S : Finset (ℕ × ℕ)) :
    (buildFirstSplit hr D σD σC).meshCount (pat123 (liftShading baseX1 S)) =
      σD.meshCount (pat12 S) := by
  rw [meshOccCount_pat123_eq_card, meshOccCount_pat12_eq_card]; symm
  refine Finset.card_bij (fun p _ ↦ (0, upperPosEmb D p.1, upperPosEmb D p.2))
    (fun p hp ↦ mem_occ123Finset.mpr
      ((isOcc123_buildFirstSplit_iff hr D σD σC S p.1 p.2).mpr (mem_occ12Finset.mp hp)))
    (fun _ _ _ _ h ↦ Prod.ext (upperPosEmb_injective D (Prod.mk.inj (Prod.mk.inj h).2).1)
      (upperPosEmb_injective D (Prod.mk.inj (Prod.mk.inj h).2).2)) fun ⟨i, u, v⟩ hq ↦ ?_
  rw [mem_occ123Finset] at hq
  cases eq_zero_of_isOcc123_liftShading_baseX1 hq
  have hdef := (isOcc123_def _ _ _ _ _).mp hq
  obtain ⟨u', rfl⟩ := exists_upperPosEmb_of_gt_zero hr D σD σC hdef.2.2.1
  obtain ⟨v', rfl⟩ := exists_upperPosEmb_of_gt_zero hr D σD σC (hdef.2.2.1.trans hdef.2.2.2.1)
  exact ⟨(u', v'), mem_occ12Finset.mpr
    ((isOcc123_buildFirstSplit_iff hr D σD σC S u' v').mp hq), rfl⟩

theorem meshOccCount_pat132_buildFirstSplit {m r : ℕ} (hr : r ≤ m) (D : UpperPosSubsets m r)
    (σD : Equiv.Perm (Fin r)) (σC : Equiv.Perm (Fin (m - r))) (S : Finset (ℕ × ℕ)) :
    (buildFirstSplit hr D σD σC).meshCount (pat132 (liftShading baseX1 S)) =
      σD.meshCount (pat21 S) := by
  rw [meshOccCount_pat132_eq_card, meshOccCount_pat21_eq_card]; symm
  refine Finset.card_bij (fun p _ ↦ (0, upperPosEmb D p.1, upperPosEmb D p.2))
    (fun p hp ↦ mem_occ132Finset.mpr
      ((isOcc132_buildFirstSplit_iff hr D σD σC S p.1 p.2).mpr (mem_occ21Finset.mp hp)))
    (fun _ _ _ _ h ↦ Prod.ext (upperPosEmb_injective D (Prod.mk.inj (Prod.mk.inj h).2).1)
      (upperPosEmb_injective D (Prod.mk.inj (Prod.mk.inj h).2).2)) fun ⟨i, u, v⟩ hq ↦ ?_
  rw [mem_occ132Finset] at hq
  cases eq_zero_of_isOcc132_liftShading_baseX1 hq
  have hdef := (isOcc132_def _ _ _ _ _).mp hq
  obtain ⟨u', rfl⟩ := exists_upperPosEmb_of_gt_zero hr D σD σC (hdef.2.2.1.trans hdef.2.2.2.1)
  obtain ⟨v', rfl⟩ := exists_upperPosEmb_of_gt_zero hr D σD σC hdef.2.2.1
  exact ⟨(u', v'), mem_occ21Finset.mpr
    ((isOcc132_buildFirstSplit_iff hr D σD σC S u' v').mp hq), rfl⟩

/-- Exact binomial-factorial polynomial identity for type-`X^(1)` shadings on `S_{m+1}`. -/
theorem polyT_liftShading_baseX1 (m : ℕ) (S : Finset (ℕ × ℕ)) :
    polyT (m + 1) (liftShading baseX1 S) =
      ∑ i ∈ Finset.range (m + 1),
        MvPolynomial.C (m.choose i * (m - i).factorial) * polyH i S := by
  rw [polyT_def, jointDistPoly_def, ← (firstSplitSigmaEquiv m).sum_comp, Fintype.sum_sigma]
  have hterm : ∀ r : Fin (m + 1),
      (∑ x : UpperPosSubsets m r.val × Equiv.Perm (Fin r.val) × Equiv.Perm (Fin (m - r.val)),
        MvPolynomial.X (0 : Fin 2) ^
            (firstSplitSigmaEquiv m ⟨r, x⟩).meshCount (pat123 (liftShading baseX1 S)) *
          MvPolynomial.X (1 : Fin 2) ^
            (firstSplitSigmaEquiv m ⟨r, x⟩).meshCount (pat132 (liftShading baseX1 S))) =
      MvPolynomial.C (m.choose r.val * (m - r.val).factorial) * polyH r.val S := fun r ↦ by
    simp only [firstSplitSigmaEquiv_apply, meshOccCount_pat123_buildFirstSplit,
      meshOccCount_pat132_buildFirstSplit]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcardD : Fintype.card (UpperPosSubsets m r.val) = m.choose r.val := by
      dsimp only [UpperPosSubsets]
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcardD, polyH_def, jointDistPoly_def]
    simp only [nsmul_eq_mul, ← Finset.mul_sum]
    rw [← mul_assoc, ← Nat.cast_mul, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  simp_rw [hterm]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ MvPolynomial.C (m.choose i * (m - i).factorial) * polyH i S) (m + 1)

/-- Exact binomial-factorial count expansion for type-`X^(1)` shadings on `S_{m+1}`. -/
theorem cardT_liftShading_baseX1 (m : ℕ) (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    cardT (m + 1) (liftShading baseX1 S) k ℓ =
      ∑ i ∈ Finset.range (m + 1), m.choose i * (m - i).factorial * cardH i S k ℓ := by
  have h := congrArg (fun P : MvPolynomial (Fin 2) ℕ ↦
    P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ)) (polyT_liftShading_baseX1 m S)
  rw [polyT_def, coeff_jointDistPoly, ← cardT_def, MvPolynomial.coeff_sum] at h
  exact h.trans (Finset.sum_congr rfl fun i _ ↦ by
    rw [MvPolynomial.coeff_C_mul, polyH_def, coeff_jointDistPoly, ← cardH_def])

/-! ### Lemma 2.1 (`reduction_lemma`) and `baseX1` / `baseY1` symmetry transfer -/

private lemma binom_factorial_sum_eq_iff (f g : ℕ → ℕ) :
    (∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), m.choose i * (m - i).factorial * f i =
        ∑ i ∈ Finset.range (m + 1), m.choose i * (m - i).factorial * g i) ↔
      ∀ n : ℕ, f n = g n := by
  refine ⟨fun h n ↦ ?_, fun h m ↦ Finset.sum_congr rfl fun i _ ↦ by rw [h i]⟩
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    have hm := h m
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hm
    have hpre : ∑ i ∈ Finset.range m, m.choose i * (m - i).factorial * f i =
        ∑ i ∈ Finset.range m, m.choose i * (m - i).factorial * g i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    simp only [Nat.choose_self, Nat.sub_self, Nat.factorial_zero, one_mul, hpre] at hm
    exact Nat.add_left_cancel hm

/-- Shared length-2 joint distribution iff shared type-`X^(1)` length-3 joint distribution. -/
theorem sameJointDistribution_liftShading_baseX1_iff (S₁ S₂ : Finset (ℕ × ℕ)) :
    SameJointDistribution123And132 (liftShading baseX1 S₁) (liftShading baseX1 S₂) ↔
      SameJointDistribution12And21 S₁ S₂ := by
  rw [sameJointDistribution123And132_iff, sameJointDistribution12And21_iff,
    sameJointDist_def, sameJointDist_def]
  refine ⟨fun h n k ℓ ↦ (binom_factorial_sum_eq_iff
    (fun i ↦ jointMeshCount i (pat12 S₁) (pat21 S₁) k ℓ)
    (fun i ↦ jointMeshCount i (pat12 S₂) (pat21 S₂) k ℓ)).mp (fun m ↦ ?_) n,
    fun h n k ℓ ↦ ?_⟩
  · simpa only [← pat123_def, ← pat132_def, ← cardT_def, cardT_liftShading_baseX1, cardH_def]
      using h (m + 1) k ℓ
  · cases n with
    | zero => simp [jointMeshCount_zero]
    | succ m =>
      simpa only [← pat123_def, ← pat132_def, ← cardT_def, cardT_liftShading_baseX1, cardH_def]
        using (binom_factorial_sum_eq_iff _ _).mpr (fun i ↦ h i k ℓ) m

theorem sameJointDistribution_liftShading_baseX1 {S₁ S₂ : Finset (ℕ × ℕ)}
    (h : SameJointDistribution12And21 S₁ S₂) :
    SameJointDistribution123And132 (liftShading baseX1 S₁) (liftShading baseX1 S₂) :=
  (sameJointDistribution_liftShading_baseX1_iff S₁ S₂).mpr h

/-- **Lemma 2.1 (`reduction-lemma`)**: for type-`X^(1)` mesh patterns, `(123, liftShading baseX1 S)`
and `(132, liftShading baseX1 S)` are jointly equidistributed if and only if `(12, S)` and `(21, S)`
are jointly equidistributed. -/
theorem reduction_lemma (S : Finset (ℕ × ℕ)) :
    IsJointlyEquidistributed123And132 (liftShading baseX1 S) ↔
      IsJointlyEquidistributed12And21 S := by
  rw [isJointlyEquidistributed123And132_iff, isJointlyEquidistributed12And21_iff,
    isJointEquidistributed_def, isJointEquidistributed_def]
  refine ⟨fun h n k ℓ ↦ (binom_factorial_sum_eq_iff
    (fun i ↦ jointMeshCount i (pat12 S) (pat21 S) k ℓ)
    (fun i ↦ jointMeshCount i (pat12 S) (pat21 S) ℓ k)).mp (fun m ↦ ?_) n,
    fun h n k ℓ ↦ ?_⟩
  · simpa only [← pat123_def, ← pat132_def, ← cardT_def, cardT_liftShading_baseX1, cardH_def]
      using h (m + 1) k ℓ
  · cases n with
    | zero => simp [jointMeshCount_zero, and_comm]
    | succ m =>
      simpa only [← pat123_def, ← pat132_def, ← cardT_def, cardT_liftShading_baseX1, cardH_def]
        using (binom_factorial_sum_eq_iff _ _).mpr (fun i ↦ h i k ℓ) m

/-- Dual reduction lemma for type-`Y^(1)` shadings via inverse (`transposeShading`). -/
theorem reduction_lemma_baseY1 (S : Finset (ℕ × ℕ)) :
    IsJointlyEquidistributed123And132 (liftShading baseY1 S) ↔
      IsJointlyEquidistributed12And21 S := by
  rw [← isJointlyEquidistributed123And132_transposeShading_iff,
    transposeShading_liftShading, transposeShading_baseY1,
    reduction_lemma, isJointlyEquidistributed12And21_iff, isJointlyEquidistributed12And21_iff]
  exact ((sameJointDistribution12And21_iff _ _).mp sameJointDistribution12And21_inv).symm
    |>.isJointEquidistributed_iff

theorem isJointlyEquidistributed_liftShading_baseX1_of_horizSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsHorizSymm2 S) : IsJointlyEquidistributed123And132 (liftShading baseX1 S) :=
  (reduction_lemma S).mpr (isJointlyEquidistributed12And21_of_isHorizSymm2 hS)

theorem isJointlyEquidistributed_liftShading_baseX1_of_vertSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsVertSymm2 S) : IsJointlyEquidistributed123And132 (liftShading baseX1 S) :=
  (reduction_lemma S).mpr (isJointlyEquidistributed12And21_of_isVertSymm2 hS)

theorem isJointlyEquidistributed_liftShading_baseY1_of_horizSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsHorizSymm2 S) : IsJointlyEquidistributed123And132 (liftShading baseY1 S) :=
  (reduction_lemma_baseY1 S).mpr
    (isJointlyEquidistributed12And21_of_isHorizSymm2 hS)

theorem isJointlyEquidistributed_liftShading_baseY1_of_vertSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsVertSymm2 S) : IsJointlyEquidistributed123And132 (liftShading baseY1 S) :=
  (reduction_lemma_baseY1 S).mpr
    (isJointlyEquidistributed12And21_of_isVertSymm2 hS)

/-! ### Subsection 2.1 (Table 2): `X^(1)_1..16` and `Y^(1)_1..16` via symmetry -/

theorem innerX1_horiz_or_vert_symm_one_to_sixteen {j : ℕ} (hj1 : 1 ≤ j) (hj16 : j ≤ 16) :
    IsHorizSymm2 (innerX1 j) ∨ IsVertSymm2 (innerX1 j) := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide
  | 0 | _ + 17 => omega

/-- Subsection 2.1 (Table 2): every `X^(1)_j` (`1 ≤ j ≤ 16`) is jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingX1_one_to_sixteen {j : ℕ} (hj1 : 1 ≤ j) (hj16 : j ≤ 16) :
    IsJointlyEquidistributed123And132 (shadingX1 j) := by
  rcases innerX1_horiz_or_vert_symm_one_to_sixteen hj1 hj16 with h | h
  · exact isJointlyEquidistributed_liftShading_baseX1_of_horizSymm2 h
  · exact isJointlyEquidistributed_liftShading_baseX1_of_vertSymm2 h

/-- Subsection 2.1 (Table 2): every `Y^(1)_j` (`1 ≤ j ≤ 16`) is jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingY1_one_to_sixteen {j : ℕ} (hj1 : 1 ≤ j) (hj16 : j ≤ 16) :
    IsJointlyEquidistributed123And132 (shadingY1 j) := by
  rw [← transposeShading_shadingX1, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX1_one_to_sixteen hj1 hj16

theorem sameJointDistribution_shadingX1_shadingY1 (j : ℕ) :
    SameJointDistribution123And132 (shadingX1 j) (shadingY1 j) := by
  rw [← transposeShading_shadingX1]
  exact sameJointDistribution123And132_transposeShading

theorem transposeShading_eq_image_swap (R : Finset (ℕ × ℕ)) :
    transposeShading R = R.image Prod.swap := by
  ext ⟨x, y⟩
  simp only [mem_transposeShading, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨y, x, h, rfl, rfl⟩, fun ⟨_, _, h, hx, hy⟩ ↦ hx ▸ hy ▸ h⟩

private lemma sameJointDistribution_eight_orbit (j₁ j₂ j₃ j₄ : ℕ)
    (h12 : vertFlip2 (horizFlip2 (innerX1 j₁)) = innerX1 j₂)
    (h13 : (innerX1 j₁).image Prod.swap = innerX1 j₃)
    (h24 : (innerX1 j₂).image Prod.swap = innerX1 j₄) {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 j₁, shadingX1 j₂, shadingX1 j₃, shadingX1 j₄,
      shadingY1 j₁, shadingY1 j₂, shadingY1 j₃, shadingY1 j₄} : Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 j₁) := by
  have h₂₁ : SameJointDistribution12And21 (innerX1 j₂) (innerX1 j₁) := by
    rw [← h12]; exact sameJointDistribution12And21_symm
      (sameJointDistribution12And21_revComplement (innerX1_le_two j₁))
  have h₃₁ : SameJointDistribution12And21 (innerX1 j₃) (innerX1 j₁) := by
    rw [← h13, ← transposeShading_eq_image_swap]; exact sameJointDistribution12And21_symm
      sameJointDistribution12And21_inv
  have h₄₂ : SameJointDistribution12And21 (innerX1 j₄) (innerX1 j₂) := by
    rw [← h24, ← transposeShading_eq_image_swap]; exact sameJointDistribution12And21_symm
      sameJointDistribution12And21_inv
  have hX2 := sameJointDistribution_liftShading_baseX1 h₂₁
  have hX3 := sameJointDistribution_liftShading_baseX1 h₃₁
  have hX4 := sameJointDistribution_liftShading_baseX1 (sameJointDistribution12And21_trans h₄₂ h₂₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sameJointDistribution123And132_refl _
  · exact hX2
  · exact hX3
  · exact hX4
  · exact sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 j₁)
  · exact sameJointDistribution123And132_trans
      (sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 j₂)) hX2
  · exact sameJointDistribution123And132_trans
      (sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 j₃)) hX3
  · exact sameJointDistribution123And132_trans
      (sameJointDistribution123And132_symm (sameJointDistribution_shadingX1_shadingY1 j₄)) hX4

/-- Row 1 of Table 2: `{X^(1)_1..4, Y^(1)_1..4}` share the joint distribution of `X^(1)_1`. -/
theorem sameJointDistribution_table2_row1 {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 1, shadingX1 2, shadingX1 3, shadingX1 4,
      shadingY1 1, shadingY1 2, shadingY1 3, shadingY1 4} : Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 1) :=
  sameJointDistribution_eight_orbit 1 2 3 4 (by decide) (by decide) (by decide) hR

/-- Row 2 of Table 2: `{X^(1)_5..8, Y^(1)_5..8}` share the joint distribution of `X^(1)_5`. -/
theorem sameJointDistribution_table2_row2 {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 5, shadingX1 6, shadingX1 7, shadingX1 8,
      shadingY1 5, shadingY1 6, shadingY1 7, shadingY1 8} : Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 5) :=
  sameJointDistribution_eight_orbit 5 6 7 8 (by decide) (by decide) (by decide) hR

/-- Row 3 of Table 2: `{X^(1)_9..12, Y^(1)_9..12}` share the joint distribution of `X^(1)_9`. -/
theorem sameJointDistribution_table2_row3 {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 9, shadingX1 10, shadingX1 11, shadingX1 12,
      shadingY1 9, shadingY1 10, shadingY1 11, shadingY1 12} : Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 9) :=
  sameJointDistribution_eight_orbit 9 10 11 12 (by decide) (by decide) (by decide) hR

/-- Row 4 of Table 2: `{X^(1)_13..16, Y^(1)_13..16}` share the joint distribution of `X^(1)_13`. -/
theorem sameJointDistribution_table2_row4 {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 13, shadingX1 14, shadingX1 15, shadingX1 16,
      shadingY1 13, shadingY1 14, shadingY1 15, shadingY1 16} : Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 13) :=
  sameJointDistribution_eight_orbit 13 14 15 16 (by decide) (by decide) (by decide) hR

/-! ### Theorem 2.7 (`thm-pair-Ding-all`, Table 3): `X^(1)_19..22` and `Y^(1)_19..22` -/

private lemma consec_and_max_of_no_intruder_innerX1_nineteen {n : ℕ} {π : Equiv.Perm (Fin n)}
    {u v : Fin n} (huv : u < v)
    (hno : ∀ t : Fin n, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ innerX1 19) :
    v.val = u.val + 1 ∧ (max (π u) (π v)).val = n - 1 := by
  have hconsec : v.val = u.val + 1 := by
    by_contra hne
    let t : Fin n := ⟨u.val + 1, by omega⟩
    have htu : u < t := by change u.val < u.val + 1; omega
    have htv : t < v := by change u.val + 1 < v.val; omega
    apply hno t (ne_of_gt htu) (ne_of_lt htv)
    rw [boxCoord_pair π huv]
    simp only [not_le_of_gt htu, htv.le, ↓reduceIte]; split_ifs <;> decide
  refine ⟨hconsec, ?_⟩
  by_contra hne
  have hlt : (max (π u) (π v)).val < n - 1 := by have := (max (π u) (π v)).isLt; omega
  let t : Fin n := π.symm ⟨n - 1, by have := u.isLt; omega⟩
  have hmaxlt : max (π u) (π v) < π t := by rw [Fin.lt_def]; simpa [t] using hlt
  have htu : t ≠ u := fun h ↦ ne_of_gt ((le_max_left _ _).trans_lt hmaxlt) (h ▸ rfl)
  have htv : t ≠ v := fun h ↦ ne_of_gt ((le_max_right _ _).trans_lt hmaxlt) (h ▸ rfl)
  apply hno t htu htv
  rw [boxCoord_pair π huv]
  have hn1 : ¬ (π t ≤ min (π u) (π v)) := not_le_of_gt (min_le_max.trans_lt hmaxlt)
  have hn2 : ¬ (π t ≤ max (π u) (π v)) := not_le_of_gt hmaxlt
  have hnotmid : t ≤ u ∨ ¬ (t ≤ v) := by
    have := fun h ↦ htu (Fin.ext h); have := fun h ↦ htv (Fin.ext h)
    rw [Fin.le_def, Fin.le_def]; omega
  rcases hnotmid with htu' | htv'
  · simp only [htu', hn1, hn2, ↓reduceIte]; decide
  · simp only [show ¬ (t ≤ u) from fun h ↦ htv' (h.trans huv.le), htv', hn1, hn2, ↓reduceIte]
    decide

theorem meshOccCount_pat12_innerX1_nineteen_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat12 (innerX1 19)) ≤ 1 := by
  refine meshOccCount_pat12_le_one_of_unique fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc12_def] at h₁ h₂
  have p₁ := consec_and_max_of_no_intruder_innerX1_nineteen h₁.1 h₁.2.2
  have p₂ := consec_and_max_of_no_intruder_innerX1_nineteen h₂.1 h₂.2.2
  rw [max_eq_right h₁.2.1.le] at p₁; rw [max_eq_right h₂.2.1.le] at p₂
  cases π.injective (Fin.ext (p₁.2.trans p₂.2.symm))
  exact ⟨Fin.ext (by omega), rfl⟩

theorem meshOccCount_pat21_innerX1_nineteen_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat21 (innerX1 19)) ≤ 1 := by
  refine meshOccCount_pat21_le_one_of_unique fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc21_def] at h₁ h₂
  have p₁ := consec_and_max_of_no_intruder_innerX1_nineteen h₁.1 h₁.2.2
  have p₂ := consec_and_max_of_no_intruder_innerX1_nineteen h₂.1 h₂.2.2
  rw [max_eq_left h₁.2.1.le] at p₁; rw [max_eq_left h₂.2.1.le] at p₂
  cases π.injective (Fin.ext (p₁.2.trans p₂.2.symm))
  exact ⟨rfl, Fin.ext (by omega)⟩

theorem isJointlyEquidistributed12And21_innerX1_nineteen :
    IsJointlyEquidistributed12And21 (innerX1 19) :=
  isJointlyEquidistributed12And21_of_occ_le_one
    meshOccCount_pat12_innerX1_nineteen_le_one meshOccCount_pat21_innerX1_nineteen_le_one

/-- **Theorem 2.7 (`thm-pair-Ding-all`)**, shared distribution part: all eight Ding pairs
`{X^(1)_19..22, Y^(1)_19..22}` share the same joint distribution as `X^(1)_19`. -/
theorem sameJointDistribution_ding_eight_pairs {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingX1 19, shadingX1 20, shadingX1 21, shadingX1 22,
      shadingY1 19, shadingY1 20, shadingY1 21, shadingY1 22} : Finset (Finset (ℕ × ℕ)))) :
    SameJointDistribution123And132 R (shadingX1 19) := by
  have hmem : R ∈ ({shadingX1 19, shadingX1 20, shadingX1 22, shadingX1 21,
      shadingY1 19, shadingY1 20, shadingY1 22, shadingY1 21} : Finset (Finset (ℕ × ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact sameJointDistribution_eight_orbit 19 20 22 21 (by decide) (by decide) (by decide) hmem

/-- **Theorem 2.7 (`thm-pair-Ding-all`)**, `X^(1)_19..22` joint equidistribution. -/
theorem isJointlyEquidistributed_shadingX1_nineteen_to_twentytwo {j : ℕ}
    (hj19 : 19 ≤ j) (hj22 : j ≤ 22) :
    IsJointlyEquidistributed123And132 (shadingX1 j) := by
  have h19 : IsJointlyEquidistributed123And132 (shadingX1 19) :=
    (reduction_lemma (innerX1 19)).mpr isJointlyEquidistributed12And21_innerX1_nineteen
  have hmem : shadingX1 j ∈ ({shadingX1 19, shadingX1 20, shadingX1 21, shadingX1 22,
      shadingY1 19, shadingY1 20, shadingY1 21, shadingY1 22} : Finset (Finset (ℕ × ℕ))) := by
    match j with
    | 19 | 20 | 21 | 22 => simp
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
    | _ + 23 => omega
  rw [isJointlyEquidistributed123And132_iff] at h19 ⊢
  exact ((sameJointDistribution123And132_iff _ _).mp
    (sameJointDistribution123And132_symm (sameJointDistribution_ding_eight_pairs hmem)))
    |>.isJointEquidistributed_iff.mp h19

/-- **Theorem 2.7 (`thm-pair-Ding-all`)**, `Y^(1)_19..22` joint equidistribution. -/
theorem isJointlyEquidistributed_shadingY1_nineteen_to_twentytwo {j : ℕ}
    (hj19 : 19 ≤ j) (hj22 : j ≤ 22) :
    IsJointlyEquidistributed123And132 (shadingY1 j) := by
  rw [← transposeShading_shadingX1, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX1_nineteen_to_twentytwo hj19 hj22

end Papers.arxiv_2506_23148
