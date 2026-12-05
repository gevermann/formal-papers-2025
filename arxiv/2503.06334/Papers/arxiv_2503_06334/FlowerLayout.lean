module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06334.AppendixComputations
public import Papers.arxiv_2503_06334.Continuants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Closed Flowers, Layout Process, and Low-Degree Flower Formulas

Formalization of Sections 4.1–4.4.4 of Kenneth Stephenson's "A discrete Schwarzian derivative via
circle packing" (`arXiv:2503.06334`): closed flowers, Möbius normalization, reflection/reversal
and cyclic shift invariance, un-branched flowers, the Layout Process with sharp admissibility
characterization and counterexamples to the literal
formulation, 3-flowers and extraneous tangency, 4-flowers, and
explicit 5-flower and 6-flower formulas. Verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_06334

open Complex Matrix OnePoint Set SphericalPacking
open scoped MatrixGroups Pointwise

/-! ### Part 1: Cyclic Indexing, Closed Flowers, Möbius Action, Shifts, and Reversals -/

/-- Cyclic successor on `Fin n` for `n ≥ 3`. -/
def finNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
/-- Cyclic predecessor on `Fin n` for `n ≥ 3`. -/
def finPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
/-- Cyclic shift by `k` on `Fin n` for `n ≥ 3`. -/
def finShift {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.1 + k) % n, Nat.mod_lt _ (by omega)⟩
/-- Order reversal `i ↦ n - 1 - i` on `Fin n` for `n ≥ 3`. -/
def finRev {n : ℕ} (_hn : 3 ≤ n) (i : Fin n) : Fin n := ⟨n - 1 - i.1, by omega⟩
theorem finNext_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (finNext hn i).1 = (i.1 + 1) % n := by rfl
theorem finPrev_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (finPrev hn i).1 = (i.1 + n - 1) % n := by rfl
theorem finShift_val {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (i : Fin n) :
    (finShift hn k i).1 = (i.1 + k) % n := by rfl
theorem finRev_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (finRev hn i).1 = n - 1 - i.1 := by rfl
private lemma finNext_of_lt {n : ℕ} (hn : 3 ≤ n) {j : ℕ} (hj : j + 1 < n) :
    finNext hn ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by ext; simp [finNext_val, Nat.mod_eq_of_lt hj]
private lemma finNext_last {n : ℕ} (hn : 3 ≤ n) :
    finNext hn ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [finNext_val, show n - 1 + 1 = n by omega]
private lemma finPrev_of_pos {n : ℕ} (hn : 3 ≤ n) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    finPrev hn ⟨j, hjn⟩ = ⟨j - 1, by omega⟩ := by
  ext; simp [finPrev_val, show j + n - 1 = (j - 1) + n by omega,
    Nat.mod_eq_of_lt (by omega : j - 1 < n)]
private lemma finPrev_zero {n : ℕ} (hn : 3 ≤ n) :
    finPrev hn ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
  ext; simp [finPrev_val, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
private lemma finPrev_last {n : ℕ} (hn : 3 ≤ n) :
    finPrev hn ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
  ext; simp [finPrev_val, show n - 1 + n - 1 = (n - 2) + n by omega,
    Nat.mod_eq_of_lt (by omega : n - 2 < n)]
@[simp] theorem finPrev_finNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finPrev hn (finNext hn i) = i := by
  ext; simp only [finPrev_val, finNext_val]
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  · rw [show i.1 + 1 = n by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
@[simp] theorem finNext_finPrev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finNext hn (finPrev hn i) = i := by
  ext; simp only [finNext_val, finPrev_val]
  by_cases h : i.1 = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega,
      Nat.mod_self]
  · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < n), show i.1 - 1 + 1 = i.1 by omega,
      Nat.mod_eq_of_lt i.2]
@[simp] theorem finRev_finRev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRev hn (finRev hn i) = i := by
  ext; simp only [finRev_val]; omega
@[simp] theorem finNext_finRev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finNext hn (finRev hn i) = finRev hn (finPrev hn i) := by
  ext; simp only [finNext_val, finRev_val, finPrev_val]
  by_cases h : i.1 = 0
  · rw [h, Nat.sub_zero, show n - 1 + 1 = n by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  · rw [show n - 1 - i.1 + 1 = n - i.1 by omega, Nat.mod_eq_of_lt (by omega : n - i.1 < n),
      show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)]; omega
@[simp] theorem finPrev_finRev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finPrev hn (finRev hn i) = finRev hn (finNext hn i) := by
  rw [← finPrev_finNext hn (finRev hn (finNext hn i)), finNext_finRev, finPrev_finNext]
@[simp] theorem finShift_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finShift hn 0 i = i := by
  ext; simp [finShift_val, Nat.mod_eq_of_lt i.2]
theorem finNext_finShift {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (i : Fin n) :
    finNext hn (finShift hn k i) = finShift hn k (finNext hn i) := by
  ext; simp only [finNext_val, finShift_val, Nat.mod_add_mod, add_right_comm]
theorem finPrev_finShift {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (i : Fin n) :
    finPrev hn (finShift hn k i) = finShift hn k (finPrev hn i) := by
  rw [← finPrev_finNext hn (finShift hn k (finPrev hn i)), finNext_finShift, finNext_finPrev]
theorem finShift_injective {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : Function.Injective (finShift hn k) := by
  intro i j h; have h1 := congr_arg Fin.val h; simp only [finShift_val] at h1; ext
  have h2 : (i.1 + k + (n - k % n)) % n = (j.1 + k + (n - k % n)) % n := by
    rw [← Nat.mod_add_mod (i.1 + k), h1, Nat.mod_add_mod]
  have hk : k + (n - k % n) = (k / n + 1) * n := by
    have := Nat.div_add_mod k n; have := Nat.mod_lt k (by omega : 0 < n)
    rw [add_mul, one_mul, mul_comm (k / n) n]; omega
  rwa [add_assoc, hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2,
    add_assoc, hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2] at h2
theorem finRev_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (finRev hn) :=
  Function.Involutive.injective (finRev_finRev hn)
/-- A closed `n`-flower `{C; c₀, …, c_{n-1}}` (`n ≥ 3`) of generalized discs on `OnePoint ℂ`. -/
@[ext] structure ClosedFlower (n : ℕ) (hn : 3 ≤ n) where
  /-- Central generalized disc `C`. -/ center : GeneralizedDisc
  /-- Ordered cyclic chain of petals `c₀, …, c_{n-1}`. -/ petal : Fin n → GeneralizedDisc
  /-- Every petal is externally tangent to the central disc `C`. -/
  tangCenter : ∀ i : Fin n, center.AreTangent (petal i)
  /-- Consecutive petals around the flower are externally tangent. -/
  tangAdj : ∀ i : Fin n, (petal i).AreTangent (petal (finNext hn i))

namespace ClosedFlower
variable {n : ℕ} {hn : 3 ≤ n} (F : ClosedFlower n hn)
/-- Geometric patch `p_i = {c_i, C | c_{i-1}, c_{i+1}}` along spoke `{c_i, C}`. -/
def patch (i : Fin n) : GeometricPatch where
  cv := F.petal i; cw := F.center; ca := F.petal (finPrev hn i); cb := F.petal (finNext hn i)
  tangVW := (F.tangCenter i).symm; tangWA := F.tangCenter (finPrev hn i)
  tangAV := by simpa only [finNext_finPrev] using F.tangAdj (finPrev hn i)
  tangVB := F.tangAdj i; tangBC := (F.tangCenter (finNext hn i)).symm
@[simp] theorem patch_cv (i : Fin n) : (F.patch i).cv = F.petal i := by rfl
@[simp] theorem patch_cw (i : Fin n) : (F.patch i).cw = F.center := by rfl
@[simp] theorem patch_ca (i : Fin n) : (F.patch i).ca = F.petal (finPrev hn i) := by rfl
@[simp] theorem patch_cb (i : Fin n) : (F.patch i).cb = F.petal (finNext hn i) := by rfl
/-- Intrinsic schwarzian `s_i` of the `i`-th spoke `{c_i, C}`. -/
def schwarzian (i : Fin n) : ℝ := (F.patch i).intrinsicSchwarzian
theorem schwarzian_def (i : Fin n) : F.schwarzian i = (F.patch i).intrinsicSchwarzian := by rfl
/-- Auxiliary parameter `u_i = 1 - s_i` of the `i`-th spoke. -/
def uParam (i : Fin n) : ℝ := 1 - F.schwarzian i
theorem uParam_def (i : Fin n) : F.uParam i = 1 - F.schwarzian i := by rfl
/-- Admissibility condition `s_i < 1` (equivalently `u_i > 0`) on every spoke. -/
@[expose] def IsAdmissible : Prop := ∀ i : Fin n, F.schwarzian i < 1
theorem isAdmissible_iff_uParam_pos : F.IsAdmissible ↔ ∀ i : Fin n, 0 < F.uParam i :=
  forall_congr' fun _ ↦ by rw [uParam_def]; exact sub_pos.symm
/-- Univalence condition: distinct petals have pairwise disjoint open discs. -/
@[expose] def IsUnivalent : Prop :=
  ∀ i j : Fin n, i ≠ j → Disjoint (F.petal i).openDisc (F.petal j).openDisc
theorem isUnivalent_iff : F.IsUnivalent ↔
    ∀ i j : Fin n, i ≠ j → Disjoint (F.petal i).openDisc (F.petal j).openDisc := Iff.rfl
/-- Packing edge label `s : Fin n → ℝ` realized by an admissible closed `n`-flower. -/
@[expose] def IsPackingLabel (n : ℕ) (hn : 3 ≤ n) (s : Fin n → ℝ) : Prop :=
  ∃ F : ClosedFlower n hn, F.IsAdmissible ∧ F.schwarzian = s
/-- Packing `u`-label `u : Fin n → ℝ` realized by an admissible closed `n`-flower. -/
@[expose] def IsUPackingLabel (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ) : Prop :=
  ∃ F : ClosedFlower n hn, F.IsAdmissible ∧ F.uParam = u
/-- Left action of `PSL(2, ℂ)` on closed `n`-flowers. -/
instance instMulActionPSL : MulAction PSL(2, ℂ) (ClosedFlower n hn) where
  smul m F :=
    { center := m • F.center, petal := fun i ↦ m • F.petal i
      tangCenter := fun i ↦ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr (F.tangCenter i)
      tangAdj := fun i ↦ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr (F.tangAdj i) }
  one_smul _ := ClosedFlower.ext (one_smul _ _) (funext fun _ ↦ one_smul _ _)
  mul_smul _ _ _ := ClosedFlower.ext (mul_smul _ _ _) (funext fun _ ↦ mul_smul _ _ _)
@[simp] theorem smul_center (m : PSL(2, ℂ)) : (m • F).center = m • F.center := by rfl
@[simp] theorem smul_petal (m : PSL(2, ℂ)) (i : Fin n) : (m • F).petal i = m • F.petal i := by rfl
@[simp] theorem patch_smul (m : PSL(2, ℂ)) (i : Fin n) : (m • F).patch i = m • F.patch i := by
  ext <;> rfl
@[simp] theorem schwarzian_smul (m : PSL(2, ℂ)) : (m • F).schwarzian = F.schwarzian := by
  ext i; simp [schwarzian_def]
@[simp] theorem uParam_smul (m : PSL(2, ℂ)) : (m • F).uParam = F.uParam := by
  ext i; simp [uParam_def]
@[simp] theorem isAdmissible_smul (m : PSL(2, ℂ)) : (m • F).IsAdmissible ↔ F.IsAdmissible := by
  simp [IsAdmissible]
private lemma disjoint_psl_smul_openDisc (m : PSL(2, ℂ)) (D₁ D₂ : GeneralizedDisc) :
    Disjoint (m • D₁).openDisc (m • D₂).openDisc ↔ Disjoint D₁.openDisc D₂.openDisc := by
  simp only [GeneralizedDisc.openDisc_psl_smul, Set.disjoint_left,
    Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h p h1 h2 ↦ h (a := m • p) (by simpa using h1) (by simpa using h2),
    fun h _ h1 h2 ↦ h h1 h2⟩
@[simp] theorem isUnivalent_smul (m : PSL(2, ℂ)) : (m • F).IsUnivalent ↔ F.IsUnivalent :=
  forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ disjoint_psl_smul_openDisc m (F.petal i) (F.petal j)
end ClosedFlower

/-! ### Reflection, Reversal, Cyclic Shifts, and Lemma 4.2 -/
private lemma hermMatrix_psl_sl (m : SL(2, ℂ)) (D : GeneralizedDisc) :
    ((m : PSL(2, ℂ)) • D).hermMatrix =
      (m : Matrix (Fin 2) (Fin 2) ℂ).adjugateᴴ * D.hermMatrix *
        (m : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
  rw [GeneralizedDisc.pslMk_smul, GeneralizedDisc.hermMatrix_smul,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, m.det_coe, norm_one, inv_one, one_smul]
private lemma areTangent_conjReflect (D₁ D₂ : GeneralizedDisc) :
    D₁.conjReflect.AreTangent D₂.conjReflect ↔ D₁.AreTangent D₂ := by
  simp only [GeneralizedDisc.areTangent_def, GeneralizedDisc.openDisc_conjReflect,
    GeneralizedDisc.boundaryCircle_conjReflect, ← GeneralizedDisc.conjReflect_compl]
  refine and_congr ⟨fun h he ↦ h (by rw [he]), fun h he ↦ h <| by
      simpa using congr_arg GeneralizedDisc.conjReflect he⟩ <|
    and_congr (Set.disjoint_image_iff sphereConjMap.injective) ?_
  rw [← Set.image_inter sphereConjMap.injective, Set.image_nonempty]
/-- Orientation-preserving complex-conjugation reflection of a geometric patch, reflecting all
four discs by `conjReflect` and swapping `ca` and `cb`. -/
def GeometricPatch.reverseOrientConj (P : GeometricPatch) : GeometricPatch where
  cv := P.cv.conjReflect; cw := P.cw.conjReflect
  ca := P.cb.conjReflect; cb := P.ca.conjReflect
  tangVW := (areTangent_conjReflect P.cv P.cw).mpr P.tangVW
  tangWA := (areTangent_conjReflect P.cw P.cb).mpr P.tangBC.symm
  tangAV := (areTangent_conjReflect P.cb P.cv).mpr P.tangVB.symm
  tangVB := (areTangent_conjReflect P.cv P.ca).mpr P.tangAV.symm
  tangBC := (areTangent_conjReflect P.ca P.cw).mpr P.tangWA.symm
@[simp] theorem GeometricPatch.reverseOrientConj_cv (P : GeometricPatch) :
    P.reverseOrientConj.cv = P.cv.conjReflect := by rfl
@[simp] theorem GeometricPatch.reverseOrientConj_cw (P : GeometricPatch) :
    P.reverseOrientConj.cw = P.cw.conjReflect := by rfl
@[simp] theorem GeometricPatch.reverseOrientConj_ca (P : GeometricPatch) :
    P.reverseOrientConj.ca = P.cb.conjReflect := by rfl
@[simp] theorem GeometricPatch.reverseOrientConj_cb (P : GeometricPatch) :
    P.reverseOrientConj.cb = P.ca.conjReflect := by rfl
private def conjSL (m : SL(2, ℂ)) : SL(2, ℂ) :=
  ⟨(m : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ), by
    rw [Matrix.det_fin_two]; simp only [Matrix.map_apply, ← map_mul, ← map_sub]
    have hdet := m.det_coe; rw [Matrix.det_fin_two] at hdet; rw [hdet, map_one]⟩
private lemma conjSL_coe (m : SL(2, ℂ)) (i j : Fin 2) :
    ((conjSL m : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j = starRingEnd ℂ (m i j) := rfl
private lemma conjSL_mul (a b : SL(2, ℂ)) : conjSL (a * b) = conjSL a * conjSL b := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, conjSL_coe, Matrix.mul_apply, Fin.sum_univ_two]
private lemma conjSL_inv (a : SL(2, ℂ)) : conjSL a⁻¹ = (conjSL a)⁻¹ := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [conjSL_coe]
private lemma conjSL_neg (a : SL(2, ℂ)) : conjSL (-a) = -conjSL a := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_neg, conjSL_coe]
private lemma conjSL_smul_conjReflect (m : SL(2, ℂ)) (D : GeneralizedDisc) :
    (conjSL m : PSL(2, ℂ)) • D.conjReflect = ((m : PSL(2, ℂ)) • D).conjReflect := by
  rw [GeneralizedDisc.pslMk_smul, GeneralizedDisc.pslMk_smul, GeneralizedDisc.conjReflect_smul]
  congr 1; apply Units.ext; ext i j
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, conjSL_coe, coe_conjGL]
private lemma ofBall_conjReflect (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (GeneralizedDisc.ofBall c r hr).conjReflect = GeneralizedDisc.ofBall (star c) r hr := by
  ext <;> simp [GeneralizedDisc.alpha_ofBall, GeneralizedDisc.beta_ofBall,
    GeneralizedDisc.gamma_ofBall, RCLike.star_def]
private lemma baseCv_conjReflect : baseCv.conjReflect = baseCw := by
  rw [baseCv_def, baseCw_def, ofBall_conjReflect]; congr 1; simp [RCLike.star_def]
private lemma baseCw_conjReflect : baseCw.conjReflect = baseCv := by
  rw [← baseCv_conjReflect, GeneralizedDisc.conjReflect_conjReflect]
private lemma baseCa_conjReflect : baseCa.conjReflect = baseCa := by
  rw [baseCa_def, ofBall_conjReflect]; simp
private lemma baseCb_conjReflect : baseCb.conjReflect = baseCb := by
  rw [baseCb_def, ofBall_conjReflect]; simp
private lemma conjSL_parabolicMat_real (t s : ℝ) :
    conjSL (parabolicMat (t : ℂ) (s : ℂ)) = parabolicMat (t : ℂ) (s : ℂ) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [conjSL_coe]
private lemma baseFlipMat_conj_intrinsicPSL (s : ℝ) :
    (baseFlipMat : PSL(2, ℂ))⁻¹ * intrinsicPSL (-s) * (baseFlipMat : PSL(2, ℂ)) =
      intrinsicPSL s := by
  set P := patchSample s
  have h1 : P.intrinsicSchwarzian = s := by
    dsimp only [P]; rw [patchSample_def]; exact patchOfFaceAndSchwarzian_intrinsicSchwarzian _ s
  calc (baseFlipMat : PSL(2, ℂ))⁻¹ * intrinsicPSL (-s) * (baseFlipMat : PSL(2, ℂ))
      = (baseFlipMat : PSL(2, ℂ))⁻¹ * (edgeMobius basePatch P)⁻¹ * (baseFlipMat : PSL(2, ℂ)) := by
        rw [P.edgeMobius_basePatch, h1, intrinsicPSL_neg]
    _ = edgeMobius basePatch P.flip := by
        rw [← edgeMobius_flip basePatch P, ← baseFlipMat_smul_basePatch, edgeMobius_precomp]; group
    _ = intrinsicPSL s := by
        rw [P.flip.edgeMobius_basePatch, GeometricPatch.intrinsicSchwarzian_flip, h1]
/-- Reflecting a geometric patch by `conjReflect` and swapping `ca` and `cb` preserves its
intrinsic schwarzian. -/
@[simp] theorem GeometricPatch.intrinsicSchwarzian_conjReflect (P : GeometricPatch) :
    P.reverseOrientConj.intrinsicSchwarzian = P.intrinsicSchwarzian := by
  rw [GeometricPatch.intrinsicSchwarzian_eq_iff, edgeMobius_def]
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (TangentTriple.faceMap basePatch.faceF P.faceF)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (TangentTriple.faceMap basePatch.faceG P.faceG)
  have hAF := hA.symm ▸ TangentTriple.faceMap_smul basePatch.faceF P.faceF
  have hBG := hB.symm ▸ TangentTriple.faceMap_smul basePatch.faceG P.faceG
  have hAcv : (A : PSL(2, ℂ)) • baseCv = P.cv := by simpa using congr_arg TangentTriple.d0 hAF
  have hAcw : (A : PSL(2, ℂ)) • baseCw = P.cw := by simpa using congr_arg TangentTriple.d1 hAF
  have hAca : (A : PSL(2, ℂ)) • baseCa = P.ca := by simpa using congr_arg TangentTriple.d2 hAF
  have hBcw : (B : PSL(2, ℂ)) • baseCw = P.cw := by simpa using congr_arg TangentTriple.d0 hBG
  have hBcv : (B : PSL(2, ℂ)) • baseCv = P.cv := by simpa using congr_arg TangentTriple.d1 hBG
  have hBcb : (B : PSL(2, ℂ)) • baseCb = P.cb := by simpa using congr_arg TangentTriple.d2 hBG
  have hf_cv : (baseFlipMat : PSL(2, ℂ)) • baseCv = baseCw := by
    have h := congr_arg GeometricPatch.cv baseFlipMat_smul_basePatch
    rw [GeometricPatch.cv_smul, basePatch_cv, GeometricPatch.flip_def] at h; simpa using h
  have hf_cw : (baseFlipMat : PSL(2, ℂ)) • baseCw = baseCv := by
    have h := congr_arg GeometricPatch.cw baseFlipMat_smul_basePatch
    rw [GeometricPatch.cw_smul, basePatch_cw, GeometricPatch.flip_def] at h; simpa using h
  have hf_ca : (baseFlipMat : PSL(2, ℂ)) • baseCa = baseCb := by
    have h := congr_arg GeometricPatch.ca baseFlipMat_smul_basePatch
    rw [GeometricPatch.ca_smul, basePatch_ca, GeometricPatch.flip_def] at h; simpa using h
  have hf_cb : (baseFlipMat : PSL(2, ℂ)) • baseCb = baseCa := by
    have h := congr_arg GeometricPatch.cb baseFlipMat_smul_basePatch
    rw [GeometricPatch.cb_smul, basePatch_cb, GeometricPatch.flip_def] at h; simpa using h
  have hF_map : TangentTriple.faceMap basePatch.faceF P.reverseOrientConj.faceF =
      (conjSL B : PSL(2, ℂ)) * (baseFlipMat : PSL(2, ℂ)) := by
    rw [TangentTriple.faceMap_eq_iff]; apply TangentTriple.ext
    · rw [TangentTriple.d0_psl_smul, mul_smul, GeometricPatch.faceF_d0, basePatch_cv, hf_cv,
        ← baseCv_conjReflect, conjSL_smul_conjReflect, hBcv]; simp
    · rw [TangentTriple.d1_psl_smul, mul_smul, GeometricPatch.faceF_d1, basePatch_cw, hf_cw,
        ← baseCw_conjReflect, conjSL_smul_conjReflect, hBcw]; simp
    · rw [TangentTriple.d2_psl_smul, mul_smul, GeometricPatch.faceF_d2, basePatch_ca, hf_ca,
        ← baseCb_conjReflect, conjSL_smul_conjReflect, hBcb]; simp
  have hG_map : TangentTriple.faceMap basePatch.faceG P.reverseOrientConj.faceG =
      (conjSL A : PSL(2, ℂ)) * (baseFlipMat : PSL(2, ℂ)) := by
    rw [TangentTriple.faceMap_eq_iff]; apply TangentTriple.ext
    · rw [TangentTriple.d0_psl_smul, mul_smul, GeometricPatch.faceG_d0, basePatch_cw, hf_cw,
        ← baseCw_conjReflect, conjSL_smul_conjReflect, hAcw]; simp
    · rw [TangentTriple.d1_psl_smul, mul_smul, GeometricPatch.faceG_d1, basePatch_cv, hf_cv,
        ← baseCv_conjReflect, conjSL_smul_conjReflect, hAcv]; simp
    · rw [TangentTriple.d2_psl_smul, mul_smul, GeometricPatch.faceG_d2, basePatch_cb, hf_cb,
        ← baseCa_conjReflect, conjSL_smul_conjReflect, hAca]; simp
  have hAB : ((A⁻¹ * B : SL(2, ℂ)) : PSL(2, ℂ)) = intrinsicPSL (-P.intrinsicSchwarzian) := by
    have he := P.edgeMobius_basePatch; rw [edgeMobius_def, ← hA, ← hB] at he
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, intrinsicPSL_neg, ← he,
      _root_.mul_inv_rev, inv_inv]
  have hpar_conj : conjSL (parabolicMat 1 ((-P.intrinsicSchwarzian : ℝ) : ℂ)) =
      parabolicMat 1 ((-P.intrinsicSchwarzian : ℝ) : ℂ) := by
    simpa using conjSL_parabolicMat_real 1 (-P.intrinsicSchwarzian)
  have hconjAB : ((conjSL (A⁻¹ * B) : SL(2, ℂ)) : PSL(2, ℂ)) =
      intrinsicPSL (-P.intrinsicSchwarzian) := by
    rw [intrinsicPSL_def, parabolicAt_def, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
      at hAB ⊢
    rcases hAB with h | h
    · left; rw [← h, hpar_conj]
    · right; rw [← neg_eq_iff_eq_neg.mpr h, conjSL_neg, hpar_conj, neg_neg]
  rw [hF_map, hG_map, _root_.mul_inv_rev]
  calc (baseFlipMat : PSL(2, ℂ))⁻¹ * (conjSL A : PSL(2, ℂ))⁻¹ *
        ((conjSL B : PSL(2, ℂ)) * (baseFlipMat : PSL(2, ℂ)))
      = (baseFlipMat : PSL(2, ℂ))⁻¹ * ((conjSL (A⁻¹ * B) : SL(2, ℂ)) : PSL(2, ℂ)) *
          (baseFlipMat : PSL(2, ℂ)) := by
        rw [conjSL_mul, conjSL_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group
    _ = intrinsicPSL P.intrinsicSchwarzian := by
        rw [hconjAB, baseFlipMat_conj_intrinsicPSL]

namespace ClosedFlower
variable {n : ℕ} {hn : 3 ≤ n} (F : ClosedFlower n hn)
/-- Cyclic rotation of a closed flower's petals by `k` steps. -/
def rotate (k : ℕ) : ClosedFlower n hn where
  center := F.center; petal i := F.petal (finShift hn k i)
  tangCenter i := F.tangCenter (finShift hn k i)
  tangAdj i := by rw [← finNext_finShift]; exact F.tangAdj (finShift hn k i)
@[simp] theorem rotate_center (k : ℕ) : (F.rotate k).center = F.center := by rfl
@[simp] theorem rotate_petal (k : ℕ) (i : Fin n) :
    (F.rotate k).petal i = F.petal (finShift hn k i) := by rfl
@[simp] theorem patch_rotate (k : ℕ) (i : Fin n) :
    (F.rotate k).patch i = F.patch (finShift hn k i) := by
  ext <;> simp [finPrev_finShift, finNext_finShift]
@[simp] theorem schwarzian_rotate (k : ℕ) (i : Fin n) :
    (F.rotate k).schwarzian i = F.schwarzian (finShift hn k i) := by simp [schwarzian_def]
@[simp] theorem uParam_rotate (k : ℕ) (i : Fin n) :
    (F.rotate k).uParam i = F.uParam (finShift hn k i) := by simp [uParam_def]
@[simp] theorem isAdmissible_rotate (k : ℕ) : (F.rotate k).IsAdmissible ↔ F.IsAdmissible := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ by simpa using h (finShift hn k i)⟩
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp (finShift_injective hn k)) i
  simpa [hj] using h j
@[simp] theorem isUnivalent_rotate (k : ℕ) : (F.rotate k).IsUnivalent ↔ F.IsUnivalent := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h _ _ fun he ↦ hij (finShift_injective hn k he)⟩
  obtain ⟨i', rfl⟩ := (Finite.injective_iff_surjective.mp (finShift_injective hn k)) i
  obtain ⟨j', rfl⟩ := (Finite.injective_iff_surjective.mp (finShift_injective hn k)) j
  exact h i' j' fun he ↦ hij (congr_arg _ he)
/-- Orientation-preserving reversal of a closed flower: reflects all discs by `conjReflect`
and reverses the petal order `i ↦ n - 1 - i`. -/
def reverse : ClosedFlower n hn where
  center := F.center.conjReflect; petal i := (F.petal (finRev hn i)).conjReflect
  tangCenter i := (areTangent_conjReflect _ _).mpr (F.tangCenter (finRev hn i))
  tangAdj i := by
    rw [← finPrev_finRev]
    exact (areTangent_conjReflect _ _).mpr
      (by simpa only [finNext_finPrev] using (F.tangAdj (finPrev hn (finRev hn i))).symm)
@[simp] theorem reverse_center : F.reverse.center = F.center.conjReflect := by rfl
@[simp] theorem reverse_petal (i : Fin n) :
    F.reverse.petal i = (F.petal (finRev hn i)).conjReflect := by rfl
@[simp] theorem patch_reverse (i : Fin n) :
    F.reverse.patch i = (F.patch (finRev hn i)).reverseOrientConj := by
  ext <;> simp [finNext_finRev, finPrev_finRev]
@[simp] theorem schwarzian_reverse (i : Fin n) :
    F.reverse.schwarzian i = F.schwarzian (finRev hn i) := by simp [schwarzian_def]
@[simp] theorem uParam_reverse (i : Fin n) :
    F.reverse.uParam i = F.uParam (finRev hn i) := by simp [uParam_def]
@[simp] theorem isAdmissible_reverse : F.reverse.IsAdmissible ↔ F.IsAdmissible :=
  ⟨fun h i ↦ by simpa using h (finRev hn i), fun h i ↦ by simpa using h (finRev hn i)⟩
@[simp] theorem isUnivalent_reverse : F.reverse.IsUnivalent ↔ F.IsUnivalent := by
  have hdisj (D₁ D₂ : GeneralizedDisc) :
      Disjoint D₁.conjReflect.openDisc D₂.conjReflect.openDisc ↔
        Disjoint D₁.openDisc D₂.openDisc := by
    rw [GeneralizedDisc.openDisc_conjReflect, GeneralizedDisc.openDisc_conjReflect]
    exact Set.disjoint_image_iff sphereConjMap.injective
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h' := h (finRev hn i) (finRev hn j) fun he ↦ hij (finRev_injective hn he)
    simpa only [reverse_petal, finRev_finRev, hdisj] using h'
  · rw [reverse_petal, reverse_petal, hdisj]
    exact h (finRev hn i) (finRev hn j) fun he ↦ hij (finRev_injective hn he)
/-- Lemma 4.2, cyclic shift part for `s`-labels. -/
theorem isPackingLabel_rotate {s : Fin n → ℝ} (hs : IsPackingLabel n hn s) (k : ℕ) :
    IsPackingLabel n hn (fun i ↦ s (finShift hn k i)) := by
  obtain ⟨F, hAdm, rfl⟩ := hs
  exact ⟨F.rotate k, (isAdmissible_rotate F k).mpr hAdm, funext fun i ↦ schwarzian_rotate F k i⟩
/-- Lemma 4.2, reversal part for `s`-labels. -/
theorem isPackingLabel_reverse {s : Fin n → ℝ} (hs : IsPackingLabel n hn s) :
    IsPackingLabel n hn (fun i ↦ s (finRev hn i)) := by
  obtain ⟨F, hAdm, rfl⟩ := hs
  exact ⟨F.reverse, (isAdmissible_reverse F).mpr hAdm, funext fun i ↦ schwarzian_reverse F i⟩
/-- Lemma 4.2, cyclic shift part for `u`-labels. -/
theorem isUPackingLabel_rotate {u : Fin n → ℝ} (hu : IsUPackingLabel n hn u) (k : ℕ) :
    IsUPackingLabel n hn (fun i ↦ u (finShift hn k i)) := by
  obtain ⟨F, hAdm, rfl⟩ := hu
  exact ⟨F.rotate k, (isAdmissible_rotate F k).mpr hAdm, funext fun i ↦ uParam_rotate F k i⟩
/-- Lemma 4.2, reversal part for `u`-labels. -/
theorem isUPackingLabel_reverse {u : Fin n → ℝ} (hu : IsUPackingLabel n hn u) :
    IsUPackingLabel n hn (fun i ↦ u (finRev hn i)) := by
  obtain ⟨F, hAdm, rfl⟩ := hu
  exact ⟨F.reverse, (isAdmissible_reverse F).mpr hAdm, funext fun i ↦ uParam_reverse F i⟩

/-! ### Normalization, Uniqueness up to Möbius, and Un-branched Flowers (§4.1) -/
/-- Initial tangent triple `(C, c₀, c₁)` of a closed flower. -/
def baseFace : TangentTriple where
  d0 := F.center; d1 := F.petal ⟨0, by omega⟩; d2 := F.petal ⟨1, by omega⟩
  tang01 := F.tangCenter ⟨0, by omega⟩
  tang12 := by simpa only [finNext_of_lt hn (by omega : 0 + 1 < n)] using F.tangAdj ⟨0, by omega⟩
  tang20 := (F.tangCenter ⟨1, by omega⟩).symm
@[simp] theorem baseFace_d0 : F.baseFace.d0 = F.center := by rfl
@[simp] theorem baseFace_d1 : F.baseFace.d1 = F.petal ⟨0, by omega⟩ := by rfl
@[simp] theorem baseFace_d2 : F.baseFace.d2 = F.petal ⟨1, by omega⟩ := by rfl
@[simp] theorem baseFace_smul (m : PSL(2, ℂ)) : (m • F).baseFace = m • F.baseFace := by
  apply TangentTriple.ext <;> simp [baseFace_d0, baseFace_d1, baseFace_d2]
/-- Normalization condition (`§4.1`): `C = normCenter`, `c₀ = normC0`, `c₁ = normC1`. -/
@[expose] def IsNormalized : Prop :=
  F.center = normCenter ∧ F.petal ⟨0, by omega⟩ = normC0 ∧ F.petal ⟨1, by omega⟩ = normC1
theorem isNormalized_iff : F.IsNormalized ↔
    F.center = normCenter ∧ F.petal ⟨0, by omega⟩ = normC0 ∧
      F.petal ⟨1, by omega⟩ = normC1 := Iff.rfl
theorem isNormalized_iff_baseFace : F.IsNormalized ↔ F.baseFace = sit1Face :=
  ⟨fun ⟨hC, h0, h1⟩ ↦ TangentTriple.ext (hC.trans sit1Face_d0.symm)
      (h0.trans sit1Face_d1.symm) (h1.trans sit1Face_d2.symm),
    fun h ↦ ⟨(congr_arg TangentTriple.d0 h).trans sit1Face_d0,
      (congr_arg TangentTriple.d1 h).trans sit1Face_d1,
      (congr_arg TangentTriple.d2 h).trans sit1Face_d2⟩⟩
/-- Every closed flower admits a unique Möbius transformation normalizing `(C, c₀, c₁)`. -/
theorem existsUnique_psl_smul_normalized : ∃! m : PSL(2, ℂ), (m • F).IsNormalized := by
  simpa only [isNormalized_iff_baseFace, baseFace_smul] using
    TangentTriple.existsUnique_psl_smul_tangentTriple F.baseFace sit1Face
/-- Canonical normalized representative of a closed flower. -/
def normalize : ClosedFlower n hn := TangentTriple.faceMap F.baseFace sit1Face • F
@[simp] theorem normalize_isNormalized : F.normalize.IsNormalized := by
  rw [isNormalized_iff_baseFace, normalize, baseFace_smul, TangentTriple.faceMap_smul]
@[simp] theorem schwarzian_normalize : F.normalize.schwarzian = F.schwarzian := schwarzian_smul F _
@[simp] theorem schwarzian_normalize_apply (i : Fin n) :
    F.normalize.schwarzian i = F.schwarzian i := congr_fun (schwarzian_normalize F) i
@[simp] theorem uParam_normalize : F.normalize.uParam = F.uParam := uParam_smul F _
@[simp] theorem uParam_normalize_apply (i : Fin n) : F.normalize.uParam i = F.uParam i :=
  congr_fun (uParam_normalize F) i
@[simp] theorem isAdmissible_normalize : F.normalize.IsAdmissible ↔ F.IsAdmissible :=
  isAdmissible_smul F _
@[simp] theorem isUnivalent_normalize : F.normalize.IsUnivalent ↔ F.IsUnivalent :=
  isUnivalent_smul F _
@[simp] theorem normalize_smul (m : PSL(2, ℂ)) : (m • F).normalize = F.normalize := by
  rw [normalize, normalize, baseFace_smul, TangentTriple.faceMap_smul_left, mul_smul, inv_smul_smul]
theorem normalize_eq_self_of_isNormalized (hF : F.IsNormalized) : F.normalize = F := by
  rw [normalize, (isNormalized_iff_baseFace F).mp hF, TangentTriple.faceMap_self, one_smul]
/-- Two closed `n`-flowers with identical intrinsic schwarzians are related by a unique Möbius
transformation in `PSL(2, ℂ)`. -/
theorem existsUnique_psl_smul_of_schwarzian_eq {F₁ F₂ : ClosedFlower n hn}
    (h : F₁.schwarzian = F₂.schwarzian) : ∃! m : PSL(2, ℂ), m • F₂ = F₁ := by
  set m := TangentTriple.faceMap F₂.baseFace F₁.baseFace
  have hm_base : (m • F₂).baseFace = F₁.baseFace := by
    rw [baseFace_smul, TangentTriple.faceMap_smul]
  have hmC : (m • F₂).center = F₁.center := congr_arg TangentTriple.d0 hm_base
  have hpet : ∀ k : ℕ, (hk : k < n) → (m • F₂).petal ⟨k, hk⟩ = F₁.petal ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih => ?_
    intro hk; match k with
    | 0 => exact congr_arg TangentTriple.d1 hm_base
    | 1 => exact congr_arg TangentTriple.d2 hm_base
    | j + 2 =>
      have hj1 : j + 1 < n := by omega
      have hface : ((m • F₂).patch ⟨j + 1, hj1⟩).faceF = (F₁.patch ⟨j + 1, hj1⟩).faceF := by
        apply TangentTriple.ext
        · rw [GeometricPatch.faceF_d0, GeometricPatch.faceF_d0, patch_cv, patch_cv]
          exact ih (j + 1) (by omega) hj1
        · rw [GeometricPatch.faceF_d1, GeometricPatch.faceF_d1, patch_cw, patch_cw]; exact hmC
        · rw [GeometricPatch.faceF_d2, GeometricPatch.faceF_d2, patch_ca, patch_ca,
            finPrev_of_pos hn (by omega) hj1]; exact ih j (by omega) (by omega)
      have hs : ((m • F₂).patch ⟨j + 1, hj1⟩).intrinsicSchwarzian =
          (F₁.patch ⟨j + 1, hj1⟩).intrinsicSchwarzian := by
        simpa [schwarzian_def] using (congr_fun h ⟨j + 1, hj1⟩).symm
      have hP : (m • F₂).patch ⟨j + 1, hj1⟩ = F₁.patch ⟨j + 1, hj1⟩ := by
        rw [eq_patchOfFaceAndSchwarzian ((m • F₂).patch ⟨j + 1, hj1⟩),
          eq_patchOfFaceAndSchwarzian (F₁.patch ⟨j + 1, hj1⟩), hface, hs]
      have hcb := congr_arg GeometricPatch.cb hP
      rwa [patch_cb, patch_cb, finNext_of_lt hn hk] at hcb
  refine ⟨m, ClosedFlower.ext hmC (funext fun i ↦ hpet i.1 i.2), fun m' hm' ↦ ?_⟩
  dsimp only at hm'; symm; rw [TangentTriple.faceMap_eq_iff, ← baseFace_smul, hm']
end ClosedFlower
private lemma flip_patch_zero_faceF {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsNormalized) : ((F.patch ⟨0, by omega⟩).flip).faceF = sit1Face := by
  rw [GeometricPatch.faceF_flip]
  apply TangentTriple.ext <;> simp [hF.1, hF.2.1, hF.2.2, finNext_of_lt hn (by omega : 0 + 1 < n)]
private lemma flip_patch_zero_cb {n : ℕ} {hn : 3 ≤ n} (F : ClosedFlower n hn) :
    ((F.patch ⟨0, by omega⟩).flip).cb = F.petal ⟨n - 1, by omega⟩ := by
  rw [GeometricPatch.flip_def]; dsimp only; rw [ClosedFlower.patch_ca, finPrev_zero hn]
private lemma patch_one_faceF {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hF : F.IsNormalized) : (F.patch ⟨1, by omega⟩).faceF = sit2Face := by
  apply TangentTriple.ext <;>
    simp [hF.1, hF.2.1, hF.2.2, finPrev_of_pos hn (j := 1) (by omega) (by omega)]
private def negSL : SL(2, ℂ) :=
  ⟨Matrix.of ![![Complex.I, 0], ![0, -Complex.I]], by rw [Matrix.det_fin_two]; simp⟩
private lemma negSL_smul_conjReflect (D : GeneralizedDisc) :
    (negSL : PSL(2, ℂ)) • D.conjReflect = D.negConjReflect := by
  apply GeneralizedDisc.hermMatrix_injective; rw [hermMatrix_psl_sl]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [negSL, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      GeneralizedDisc.hermMatrix_def, RCLike.star_def]; ring_nf; simp [Complex.I_sq])
private lemma normCenter_negConjReflect : normCenter.negConjReflect = normCenter := by
  ext <;> simp [normCenter_def]
private lemma normC0_negConjReflect : normC0.negConjReflect = normC0 := by
  ext <;> simp [normC0_def]
private lemma normPetal_negConjReflect (t r : ℝ) (hr : 0 < r) :
    (normPetal t r hr).negConjReflect = normPetal (-t) r hr := by
  rw [normPetal_def, normPetal_def]; ext <;> simp [RCLike.star_def, Complex.normSq_apply]; ring
private lemma upperRightHom_smul_normCenter (a : ℝ) :
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom (a : ℂ) • normCenter = normCenter := by
  rw [normCenter_def]; exact ((exists_real_smul_upperHalfPlane_lowerHalfPlaneAt _).mpr ⟨a, rfl⟩).1
private lemma upperRightHom_smul_normC0 (a : ℝ) :
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom (a : ℂ) • normC0 = normC0 := by
  rw [normC0_def]; exact ((exists_real_smul_upperHalfPlane_lowerHalfPlaneAt _).mpr ⟨a, rfl⟩).2
private lemma upperRightHom_smul_normPetal (a t r : ℝ) (hr : 0 < r) :
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom (a : ℂ) • normPetal t r hr =
      normPetal (t + a) r hr := by
  apply GeneralizedDisc.hermMatrix_injective
  rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, hermMatrix_psl_sl]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, normPetal_def,
      GeneralizedDisc.hermMatrix_def, GeneralizedDisc.alpha_ofBall, GeneralizedDisc.beta_ofBall,
      GeneralizedDisc.gamma_ofBall, Matrix.SpecialLinearGroup.transvection_coe,
      Complex.normSq_apply, RCLike.star_def] <;> field_simp [hrC] <;> ring

/-- Inverse Situation 2 formula for the closing petal `c_{n-1}` adjacent to `c_0 = normC0`. -/
theorem sit2_reverse_intrinsicSchwarzian {P : GeometricPatch} {t r σ : ℝ} (hr : 0 < r)
    (hσ : σ ^ 2 = 1) (hcv : P.cv = normPetal t 1 zero_lt_one) (hcw : P.cw = normCenter)
    (hca : P.ca = normPetal (t - 2 * σ * Real.sqrt r) r hr) (hcb : P.cb = normC0) :
    1 - P.intrinsicSchwarzian = σ / (Real.sqrt 3 * Real.sqrt r) := by
  set T := Matrix.ProjectiveSpecialLinearGroup.upperRightHom ((-t : ℝ) : ℂ)
  set Q : GeometricPatch := (negSL : PSL(2, ℂ)) • (T • P).reverseOrientConj
  have hQ_sch : Q.intrinsicSchwarzian = P.intrinsicSchwarzian := by simp [Q]
  have hQ_faceF : Q.faceF = sit2Face := by
    apply TangentTriple.ext
    · rw [GeometricPatch.faceF_d0, GeometricPatch.cv_smul, GeometricPatch.reverseOrientConj_cv,
        GeometricPatch.cv_smul, hcv, upperRightHom_smul_normPetal, negSL_smul_conjReflect,
        normPetal_negConjReflect, sit2Face_d0, normC1_def, normPetal_eq_iff]; exact ⟨by ring, rfl⟩
    · rw [GeometricPatch.faceF_d1, GeometricPatch.cw_smul, GeometricPatch.reverseOrientConj_cw,
        GeometricPatch.cw_smul, hcw, upperRightHom_smul_normCenter, negSL_smul_conjReflect,
        normCenter_negConjReflect, sit2Face_d1]
    · rw [GeometricPatch.faceF_d2, GeometricPatch.ca_smul, GeometricPatch.reverseOrientConj_ca,
        GeometricPatch.cb_smul, hcb, upperRightHom_smul_normC0, negSL_smul_conjReflect,
        normC0_negConjReflect, sit2Face_d2]
  have hQ_cb : Q.cb = normPetal (2 * σ * Real.sqrt r) r hr := by
    rw [GeometricPatch.cb_smul, GeometricPatch.reverseOrientConj_cb, GeometricPatch.ca_smul, hca,
      upperRightHom_smul_normPetal, negSL_smul_conjReflect, normPetal_negConjReflect,
      normPetal_eq_iff]; exact ⟨by ring, rfl⟩
  have h2 := (sit2_intrinsicSchwarzian hr hQ_faceF hQ_cb).1; rw [hQ_sch] at h2; rw [h2]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsr : Real.sqrt r ≠ 0 := by positivity
  have hσ0 : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  field_simp [h3, hsr, hσ0]; linear_combination -hσ

namespace ClosedFlower
variable {n : ℕ} {hn : 3 ≤ n}

/-- An un-branched normalized closed flower: normalized with Euclidean petals `normPetal (t i)
(r i)` for `i ≥ 1` whose tangency points are strictly increasing `t_1 < t_2 < ⋯ < t_{n-1}`. -/
@[expose] def IsUnbranchedNormalized (F : ClosedFlower n hn) : Prop :=
  F.IsNormalized ∧ ∃ (t r : Fin n → ℝ) (hr : ∀ i : Fin n, i.1 ≠ 0 → 0 < r i),
    (∀ i : Fin n, (hi : i.1 ≠ 0) → F.petal i = normPetal (t i) (r i) (hr i hi)) ∧
    (∀ i j : Fin n, 0 < i.1 → i.1 < j.1 → t i < t j)
theorem isUnbranchedNormalized_iff (F : ClosedFlower n hn) : F.IsUnbranchedNormalized ↔
    F.IsNormalized ∧ ∃ (t r : Fin n → ℝ) (hr : ∀ i : Fin n, i.1 ≠ 0 → 0 < r i),
      (∀ i : Fin n, (hi : i.1 ≠ 0) → F.petal i = normPetal (t i) (r i) (hr i hi)) ∧
      (∀ i j : Fin n, 0 < i.1 → i.1 < j.1 → t i < t j) := Iff.rfl
/-- A closed flower is un-branched if its normalized representative is un-branched. -/
@[expose] def IsUnbranched (F : ClosedFlower n hn) : Prop := F.normalize.IsUnbranchedNormalized
theorem isUnbranched_iff (F : ClosedFlower n hn) :
    F.IsUnbranched ↔ F.normalize.IsUnbranchedNormalized := Iff.rfl
@[simp] theorem isUnbranched_smul (m : PSL(2, ℂ)) (F : ClosedFlower n hn) :
    (m • F).IsUnbranched ↔ F.IsUnbranched := by simp [IsUnbranched]
theorem IsUnbranchedNormalized.isUnbranched {F : ClosedFlower n hn}
    (hF : F.IsUnbranchedNormalized) : F.IsUnbranched := by
  rwa [IsUnbranched, normalize_eq_self_of_isNormalized F hF.1]

/-- Normalized Euclidean radius `r_i` of petal `i`. -/
def normRad (F : ClosedFlower n hn) (i : Fin n) : ℝ := 1 / (F.normalize.petal i).alpha
theorem normRad_def (F : ClosedFlower n hn) (i : Fin n) :
    F.normRad i = 1 / (F.normalize.petal i).alpha := by rfl
/-- Normalized tangency coordinate `t_i` of petal `i` on `ℝ`. -/
def normTang (F : ClosedFlower n hn) (i : Fin n) : ℝ :=
  -(F.normalize.petal i).beta.re / (F.normalize.petal i).alpha
theorem normTang_def (F : ClosedFlower n hn) (i : Fin n) :
    F.normTang i = -(F.normalize.petal i).beta.re / (F.normalize.petal i).alpha := by rfl
@[simp] theorem normRad_smul (m : PSL(2, ℂ)) (F : ClosedFlower n hn) (i : Fin n) :
    (m • F).normRad i = F.normRad i := by simp [normRad]
@[simp] theorem normTang_smul (m : PSL(2, ℂ)) (F : ClosedFlower n hn) (i : Fin n) :
    (m • F).normTang i = F.normTang i := by simp [normTang]
@[simp] theorem normRad_normalize (F : ClosedFlower n hn) (i : Fin n) :
    F.normalize.normRad i = F.normRad i := by simp [normRad, normalize_eq_self_of_isNormalized]
@[simp] theorem normTang_normalize (F : ClosedFlower n hn) (i : Fin n) :
    F.normalize.normTang i = F.normTang i := by simp [normTang, normalize_eq_self_of_isNormalized]
theorem normRad_of_normPetal {F : ClosedFlower n hn} {i : Fin n} {t r : ℝ} (hr : 0 < r)
    (h : F.normalize.petal i = normPetal t r hr) : F.normRad i = r := by
  rw [normRad, h, normPetal_def, GeneralizedDisc.alpha_ofBall, one_div_one_div]
theorem normTang_of_normPetal {F : ClosedFlower n hn} {i : Fin n} {t r : ℝ} (hr : 0 < r)
    (h : F.normalize.petal i = normPetal t r hr) : F.normTang i = t := by
  rw [normTang, h, normPetal_def, GeneralizedDisc.alpha_ofBall, GeneralizedDisc.beta_ofBall]
  simp only [Complex.div_ofReal_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero]
  field_simp [hr.ne']

theorem normRad_pos {F : ClosedFlower n hn} (hF : F.IsUnbranched) (i : Fin n) (hi : i.1 ≠ 0) :
    0 < F.normRad i := by
  obtain ⟨_, t, r, hr, hp, _⟩ := hF; rw [normRad_of_normPetal (hr i hi) (hp i hi)]; exact hr i hi
theorem normalize_petal_eq_normPetal {F : ClosedFlower n hn} (hF : F.IsUnbranched) (i : Fin n)
    (hi : i.1 ≠ 0) :
    F.normalize.petal i = normPetal (F.normTang i) (F.normRad i) (normRad_pos hF i hi) := by
  obtain ⟨_, t, r, hr, hp, _⟩ := hF; rw [hp i hi, normPetal_eq_iff]
  exact ⟨(normTang_of_normPetal (hr i hi) (hp i hi)).symm,
    (normRad_of_normPetal (hr i hi) (hp i hi)).symm⟩
theorem petal_eq_normPetal {F : ClosedFlower n hn} (hF : F.IsUnbranchedNormalized) (i : Fin n)
    (hi : i.1 ≠ 0) :
    F.petal i = normPetal (F.normTang i) (F.normRad i) (normRad_pos hF.isUnbranched i hi) := by
  have h := normalize_petal_eq_normPetal hF.isUnbranched i hi
  rwa [normalize_eq_self_of_isNormalized F hF.1] at h
theorem normTang_strictMono {F : ClosedFlower n hn} (hF : F.IsUnbranched) {i j : Fin n}
    (hi : 0 < i.1) (hij : i.1 < j.1) : F.normTang i < F.normTang j := by
  obtain ⟨_, t, r, hr, hp, hmono⟩ := hF
  rw [normTang_of_normPetal (hr i (by omega)) (hp i (by omega)),
    normTang_of_normPetal (hr j (by omega)) (hp j (by omega))]; exact hmono i j hi hij
theorem normTang_one {F : ClosedFlower n hn} : F.normTang ⟨1, by omega⟩ = 0 :=
  normTang_of_normPetal zero_lt_one (by simpa [normC1_def] using F.normalize_isNormalized.2.2)
theorem normRad_one {F : ClosedFlower n hn} : F.normRad ⟨1, by omega⟩ = 1 :=
  normRad_of_normPetal zero_lt_one (by simpa [normC1_def] using F.normalize_isNormalized.2.2)
theorem normRad_last {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.normRad ⟨n - 1, by omega⟩ = 1 := by
  have htang := (F.normalize.tangAdj ⟨n - 1, by omega⟩).symm
  rw [finNext_last hn, F.normalize_isNormalized.2.1,
    normalize_petal_eq_normPetal hF ⟨n - 1, by omega⟩ (by dsimp; omega)] at htang
  exact (normC0_areTangent_normPetal_iff _ _).mp htang
theorem normTang_last {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.normTang ⟨n - 1, by omega⟩ = 2 * Real.sqrt 3 * F.uParam ⟨0, by omega⟩ := by
  have hcb : ((F.normalize.patch ⟨0, by omega⟩).flip).cb =
      normPetal (F.normTang ⟨n - 1, by omega⟩) 1 zero_lt_one := by
    rw [flip_patch_zero_cb, normalize_petal_eq_normPetal hF ⟨n - 1, by omega⟩ (by dsimp; omega),
      normPetal_eq_iff]; exact ⟨rfl, normRad_last hF⟩
  have hs0 := sit1_intrinsicSchwarzian (flip_patch_zero_faceF F.normalize_isNormalized) hcb
  rw [GeometricPatch.intrinsicSchwarzian_flip, ← schwarzian_def, schwarzian_normalize_apply] at hs0
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [uParam_def, hs0]; field_simp [h3]; ring
theorem normTang_succ_sub {F : ClosedFlower n hn} (hF : F.IsUnbranched) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j + 1 < n) :
    F.normTang ⟨j + 1, hj2⟩ - F.normTang ⟨j, by omega⟩ =
      2 * Real.sqrt (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩) := by
  have htang := F.normalize.tangAdj ⟨j, by omega⟩
  rw [finNext_of_lt hn hj2, normalize_petal_eq_normPetal hF ⟨j, by omega⟩ (by dsimp; omega),
    normalize_petal_eq_normPetal hF ⟨j + 1, hj2⟩ (by dsimp; omega)] at htang
  rcases normPetal_areTangent_two_eq _ _ htang with h | h
  · linarith
  · exfalso
    have hlt := normTang_strictMono hF (i := ⟨j, by omega⟩) (j := ⟨j + 1, hj2⟩)
      (by dsimp; omega) (by dsimp; omega)
    linarith [Real.sqrt_nonneg (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩)]
theorem uParam_zero_of_isUnbranched {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.uParam ⟨0, by omega⟩ = F.normTang ⟨n - 1, by omega⟩ / (2 * Real.sqrt 3) := by
  rw [normTang_last hF]; have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]
theorem uParam_one_of_isUnbranched {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.uParam ⟨1, by omega⟩ = 2 / (Real.sqrt 3 * F.normTang ⟨2, by omega⟩) ∧
      F.normRad ⟨2, by omega⟩ = F.normTang ⟨2, by omega⟩ ^ 2 / 4 := by
  have hcb : (F.normalize.patch ⟨1, by omega⟩).cb =
      normPetal (F.normTang ⟨2, by omega⟩) (F.normRad ⟨2, by omega⟩)
        (normRad_pos hF ⟨2, by omega⟩ (by dsimp; omega)) := by
    rw [patch_cb, finNext_of_lt hn (by omega : 1 + 1 < n),
      normalize_petal_eq_normPetal hF ⟨2, by omega⟩ (by dsimp; omega)]
  have h := sit2_intrinsicSchwarzian (normRad_pos hF ⟨2, by omega⟩ (by dsimp; omega))
    (patch_one_faceF F.normalize_isNormalized) hcb
  rwa [← schwarzian_def, schwarzian_normalize_apply, ← uParam_def] at h
theorem normTang_two_of_isUnbranched {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.normTang ⟨2, by omega⟩ = 2 / (Real.sqrt 3 * F.uParam ⟨1, by omega⟩) ∧
      F.normRad ⟨2, by omega⟩ = 1 / (3 * F.uParam ⟨1, by omega⟩ ^ 2) := by
  obtain ⟨hu1, hr2⟩ := uParam_one_of_isUnbranched hF
  have ht2_pos : 0 < F.normTang ⟨2, by omega⟩ := by
    have := normTang_strictMono hF (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
      (by dsimp; omega) (by dsimp; omega); rwa [normTang_one] at this
  have hu1_pos : 0 < F.uParam ⟨1, by omega⟩ := by rw [hu1]; positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have ht2 : F.normTang ⟨2, by omega⟩ = 2 / (Real.sqrt 3 * F.uParam ⟨1, by omega⟩) := by
    rw [hu1]; field_simp [h3, ht2_pos.ne']
  refine ⟨ht2, ?_⟩; rw [hr2, ht2]; field_simp [h3, hu1_pos.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
theorem uParam_mid_of_isUnbranched {F : ClosedFlower n hn} (hF : F.IsUnbranched) {j : ℕ}
    (hj1 : 1 < j) (hj2 : j + 1 < n) :
    F.uParam ⟨j, by omega⟩ =
      (Real.sqrt (F.normRad ⟨j, by omega⟩ / F.normRad ⟨j + 1, hj2⟩) +
        Real.sqrt (F.normRad ⟨j, by omega⟩ / F.normRad ⟨j - 1, by omega⟩)) / Real.sqrt 3 := by
  have hsubL := normTang_succ_sub hF (j := j - 1) (by omega) (by omega)
  have hsubR := normTang_succ_sub hF (j := j) (by omega) hj2
  have hL : F.normTang ⟨j - 1, by omega⟩ = F.normTang ⟨j, by omega⟩ -
      2 * (1 : ℝ) * Real.sqrt (F.normRad ⟨j - 1, by omega⟩ * F.normRad ⟨j, by omega⟩) := by
    rw [show (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ by ext; simp; omega] at hsubL; linarith
  have hR : F.normTang ⟨j + 1, hj2⟩ = F.normTang ⟨j, by omega⟩ +
      2 * (1 : ℝ) * Real.sqrt (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩) := by linarith
  have hr_prev := normRad_pos hF ⟨j - 1, by omega⟩ (by dsimp; omega)
  have hr_cur := normRad_pos hF ⟨j, by omega⟩ (by dsimp; omega)
  have hr_next := normRad_pos hF ⟨j + 1, hj2⟩ (by dsimp; omega)
  have hface : (F.normalize.patch ⟨j, by omega⟩).faceF =
      sit34Face (F.normTang ⟨j, by omega⟩) (F.normRad ⟨j - 1, by omega⟩)
        (F.normRad ⟨j, by omega⟩) hr_prev hr_cur 1 (by norm_num) := by
    apply TangentTriple.ext
    · rw [GeometricPatch.faceF_d0, patch_cv,
        normalize_petal_eq_normPetal hF ⟨j, by omega⟩ (by dsimp; omega), sit34Face_d0]
    · rw [GeometricPatch.faceF_d1, patch_cw, F.normalize_isNormalized.1, sit34Face_d1]
    · rw [GeometricPatch.faceF_d2, patch_ca, finPrev_of_pos hn (by omega) (by omega),
        normalize_petal_eq_normPetal hF ⟨j - 1, by omega⟩ (by dsimp; omega), sit34Face_d2, hL]
  have hcb : (F.normalize.patch ⟨j, by omega⟩).cb =
      normPetal (F.normTang ⟨j, by omega⟩ + 2 * (1 : ℝ) *
        Real.sqrt (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩))
        (F.normRad ⟨j + 1, hj2⟩) hr_next := by
    rw [patch_cb, finNext_of_lt hn hj2,
      normalize_petal_eq_normPetal hF ⟨j + 1, hj2⟩ (by dsimp; omega), hR]
  have h := sit34_intrinsicSchwarzian hr_prev hr_cur hr_next (by norm_num) (by norm_num) hface hcb
  rwa [← schwarzian_def, schwarzian_normalize_apply, ← uParam_def, one_mul, one_mul] at h
theorem uParam_last_of_isUnbranched {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.uParam ⟨n - 1, by omega⟩ = 1 / (Real.sqrt 3 * Real.sqrt (F.normRad ⟨n - 2, by omega⟩)) := by
  have hsub := normTang_succ_sub hF (j := n - 2) (by omega) (by omega)
  rw [show (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by ext; simp; omega,
    normRad_last hF, mul_one] at hsub
  have hca_t : F.normTang ⟨n - 2, by omega⟩ =
      F.normTang ⟨n - 1, by omega⟩ - 2 * 1 * Real.sqrt (F.normRad ⟨n - 2, by omega⟩) := by linarith
  have h := sit2_reverse_intrinsicSchwarzian (P := F.normalize.patch ⟨n - 1, by omega⟩)
    (t := F.normTang ⟨n - 1, by omega⟩) (r := F.normRad ⟨n - 2, by omega⟩) (σ := 1)
    (normRad_pos hF ⟨n - 2, by omega⟩ (by dsimp; omega)) (by norm_num) (by
      rw [patch_cv, normalize_petal_eq_normPetal hF ⟨n - 1, by omega⟩ (by dsimp; omega),
        normPetal_eq_iff]; exact ⟨rfl, normRad_last hF⟩) F.normalize_isNormalized.1 (by
      rw [patch_ca, finPrev_last hn,
        normalize_petal_eq_normPetal hF ⟨n - 2, by omega⟩ (by dsimp; omega), hca_t])
    (by rw [patch_cb, finNext_last hn, F.normalize_isNormalized.2.1])
  rwa [← schwarzian_def, schwarzian_normalize_apply, ← uParam_def] at h

/-- Every un-branched closed flower is automatically admissible (`u_i > 0` for all `i`). -/
theorem IsUnbranched.isAdmissible {F : ClosedFlower n hn} (hF : F.IsUnbranched) :
    F.IsAdmissible := by
  rw [isAdmissible_iff_uParam_pos]; intro i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, uParam_zero_of_isUnbranched hF]
    have hlt := normTang_strictMono hF (i := ⟨1, by omega⟩) (j := ⟨n - 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega); rw [normTang_one] at hlt; positivity
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, (uParam_one_of_isUnbranched hF).1]
      have hlt := normTang_strictMono hF (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
        (by dsimp; omega) (by dsimp; omega); rw [normTang_one] at hlt; positivity
    · by_cases hlast : i.1 = n - 1
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hlast, uParam_last_of_isUnbranched hF]
        have := normRad_pos hF ⟨n - 2, by omega⟩ (by dsimp; omega); positivity
      · rw [show i = ⟨i.1, i.2⟩ from rfl, uParam_mid_of_isUnbranched hF (by omega) (by omega)]
        have := normRad_pos hF ⟨i.1, i.2⟩ h0
        have := normRad_pos hF ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
        have := normRad_pos hF ⟨i.1 - 1, by omega⟩ (by dsimp; omega); positivity
end ClosedFlower

/-! ### Part 2: The Layout Process, Theorem 4.1, and Erratum #1 -/

/-- Recursive tangent-triple sequence `(c_{k+1}, normCenter, c_k)` of the Layout Process. -/
def layoutTriple (s : ℕ → ℝ) : ℕ → TangentTriple
  | 0 => sit2Face
  | k + 1 => rotateTriple 2 (patchOfFaceAndSchwarzian (layoutTriple s k) (s (k + 1))).faceG
/-- Recursive petal sequence `c_0, c_1, c_2, …` of the Layout Process. -/
def layoutPetal (s : ℕ → ℝ) : ℕ → GeneralizedDisc
  | 0 => normC0
  | k + 1 => (layoutTriple s k).d0
@[simp] theorem layoutPetal_zero (s : ℕ → ℝ) : layoutPetal s 0 = normC0 := by rfl
@[simp] theorem layoutPetal_one (s : ℕ → ℝ) : layoutPetal s 1 = normC1 := sit2Face_d0
@[simp] theorem layoutTriple_d0 (s : ℕ → ℝ) (k : ℕ) :
    (layoutTriple s k).d0 = layoutPetal s (k + 1) := by rfl
@[simp] theorem layoutTriple_d1 (s : ℕ → ℝ) : ∀ k : ℕ, (layoutTriple s k).d1 = normCenter
  | 0 => sit2Face_d1
  | k + 1 => by
      rw [layoutTriple, rotateTriple_d1]
      simpa [GeometricPatch.faceG_d0, ← GeometricPatch.faceF_d1] using layoutTriple_d1 s k
@[simp] theorem layoutTriple_d2 (s : ℕ → ℝ) : ∀ k : ℕ, (layoutTriple s k).d2 = layoutPetal s k
  | 0 => sit2Face_d2
  | k + 1 => by
      rw [layoutTriple, rotateTriple_d2]; simp [GeometricPatch.faceG_d1, ← GeometricPatch.faceF_d0]
theorem layoutPetal_succ_succ (s : ℕ → ℝ) (k : ℕ) :
    layoutPetal s (k + 2) = (patchOfFaceAndSchwarzian (layoutTriple s k) (s (k + 1))).cb := by
  rw [layoutPetal, layoutTriple, rotateTriple_d0]; simp [GeometricPatch.faceG_d2]
theorem layoutPetal_tangCenter (s : ℕ → ℝ) : ∀ k : ℕ, normCenter.AreTangent (layoutPetal s k)
  | 0 => normCenter_areTangent_normC0
  | k + 1 => (layoutTriple_d1 s k) ▸ (layoutTriple s k).tang01.symm
theorem layoutPetal_tangAdj (s : ℕ → ℝ) (k : ℕ) :
    (layoutPetal s k).AreTangent (layoutPetal s (k + 1)) :=
  (layoutTriple_d2 s k) ▸ (layoutTriple s k).tang20

/-- Closed `n`-flower (`n ≥ 4`) produced by the Layout Process with forced closure `r_{n-1} = 1`
whenever `c_{n-2}` is not tangent to `normCenter` at `∞`. -/
def layoutProcessFlower {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞) :
    ClosedFlower n (by omega) :=
  let c := layoutPetal s (n - 2)
  have hex := normPetal_eq_of_areTangent_normCenter (layoutPetal_tangCenter s (n - 2)) hfin
  let t := Classical.choose hex
  let r := Classical.choose (Classical.choose_spec hex)
  let hr : 0 < r := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  have hc : c = normPetal t r hr :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  let cLast := normPetal (t + 2 * Real.sqrt r) 1 zero_lt_one
  { center := normCenter, petal := fun i ↦ if i.1 = n - 1 then cLast else layoutPetal s i.1
    tangCenter := fun i ↦ by
      split_ifs; · exact normCenter_areTangent_normPetal _ zero_lt_one
      · exact layoutPetal_tangCenter s i.1
    tangAdj := fun i ↦ by
      by_cases hlast : i.1 = n - 1
      · simp only [hlast, ↓reduceIte,
          show (finNext (by omega : 3 ≤ n) i).1 = 0 by
            simp [finNext_val, hlast, show n - 1 + 1 = n by omega],
          show (0 : ℕ) ≠ n - 1 by omega, layoutPetal_zero]
        exact ((normC0_areTangent_normPetal_iff _ zero_lt_one).mpr rfl).symm
      · by_cases hpen : i.1 = n - 2
        · simp only [hpen, show n - 2 ≠ n - 1 by omega, ↓reduceIte,
            show (finNext (by omega : 3 ≤ n) i).1 = n - 1 by
              simp [finNext_val, hpen, show n - 2 + 1 = n - 1 by omega,
                Nat.mod_eq_of_lt (by omega : n - 1 < n)]]
          change c.AreTangent cLast; rw [hc]
          exact (normPetal_areTangent_iff t (t + 2 * Real.sqrt r) hr zero_lt_one).mpr (by
            rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hr.le]; ring)
        · simp only [hlast, ↓reduceIte,
            show (finNext (by omega : 3 ≤ n) i).1 = i.1 + 1 by
              simp [finNext_val, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)],
            show i.1 + 1 ≠ n - 1 by omega]
          exact layoutPetal_tangAdj s i.1 }

theorem layoutProcessFlower_isNormalized {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞) :
    (layoutProcessFlower hn s hfin).IsNormalized := by
  refine ⟨rfl, ?_, ?_⟩
  · change (if (0 : ℕ) = n - 1 then _ else layoutPetal s 0) = normC0; simp [show 0 ≠ n - 1 by omega]
  · change (if (1 : ℕ) = n - 1 then _ else layoutPetal s 1) = normC1; simp [show 1 ≠ n - 1 by omega]

theorem layoutProcessFlower_petal_of_lt {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞)
    {i : Fin n} (hi : i.1 < n - 1) :
    (layoutProcessFlower hn s hfin).petal i = layoutPetal s i.1 := by
  change (if i.1 = n - 1 then _ else layoutPetal s i.1) = layoutPetal s i.1; simp [Nat.ne_of_lt hi]

theorem layoutProcessFlower_petal_last {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞)
    {t r : ℝ} (hr : 0 < r) (hc : layoutPetal s (n - 2) = normPetal t r hr) :
    (layoutProcessFlower hn s hfin).petal ⟨n - 1, by omega⟩ =
      normPetal (t + 2 * Real.sqrt r) 1 zero_lt_one := by
  change (if n - 1 = n - 1 then normPetal _ 1 zero_lt_one else _) = _
  simp only [↓reduceIte, normPetal_eq_iff]
  set hex := normPetal_eq_of_areTangent_normCenter (layoutPetal_tangCenter s (n - 2)) hfin
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  obtain ⟨ht, hr'⟩ := (normPetal_eq_iff _ hr).mp (hspec.symm.trans hc)
  exact ⟨congr_arg₂ (fun a b ↦ a + 2 * Real.sqrt b) ht hr', trivial⟩

theorem layoutProcessFlower_schwarzian_input {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞)
    {i : Fin n} (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ n - 3) :
    (layoutProcessFlower hn s hfin).schwarzian i = s i.1 := by
  have hpatch : (layoutProcessFlower hn s hfin).patch i =
      patchOfFaceAndSchwarzian (layoutTriple s (i.1 - 1)) (s i.1) := by
    have hk : i.1 - 1 + 1 = i.1 := by omega
    have hk2 : i.1 - 1 + 2 = i.1 + 1 := by omega
    apply GeometricPatch.ext
    · rw [ClosedFlower.patch_cv, layoutProcessFlower_petal_of_lt hn s hfin (by omega),
        ← GeometricPatch.faceF_d0, patchOfFaceAndSchwarzian_faceF, layoutTriple_d0, hk]
    · rw [ClosedFlower.patch_cw, (layoutProcessFlower_isNormalized hn s hfin).1,
        ← GeometricPatch.faceF_d1, patchOfFaceAndSchwarzian_faceF, layoutTriple_d1]
    · rw [ClosedFlower.patch_ca, show i = ⟨i.1, i.2⟩ from rfl,
        finPrev_of_pos (by omega) (by omega) i.2,
        layoutProcessFlower_petal_of_lt hn s hfin (by dsimp; omega),
        ← GeometricPatch.faceF_d2, patchOfFaceAndSchwarzian_faceF, layoutTriple_d2]
    · rw [ClosedFlower.patch_cb, show i = ⟨i.1, i.2⟩ from rfl,
        finNext_of_lt (by omega) (by omega : i.1 + 1 < n),
        layoutProcessFlower_petal_of_lt hn s hfin (by dsimp; omega)]
      change layoutPetal s (i.1 + 1) = _; rw [← hk2, layoutPetal_succ_succ, hk]
  rw [ClosedFlower.schwarzian_def, hpatch, patchOfFaceAndSchwarzian_intrinsicSchwarzian]

theorem layoutProcessFlower_schwarzian_last_lt_one {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞) :
    (layoutProcessFlower hn s hfin).schwarzian ⟨n - 1, by omega⟩ < 1 := by
  obtain ⟨t, r, hr, hc⟩ :=
    normPetal_eq_of_areTangent_normCenter (layoutPetal_tangCenter s (n - 2)) hfin
  have h := sit2_reverse_intrinsicSchwarzian
    (P := (layoutProcessFlower hn s hfin).patch ⟨n - 1, by omega⟩)
    (t := t + 2 * Real.sqrt r) (r := r) (σ := 1) hr (by norm_num)
    (layoutProcessFlower_petal_last hn s hfin hr hc)
    (layoutProcessFlower_isNormalized hn s hfin).1
    (by
      rw [ClosedFlower.patch_ca, finPrev_last (by omega),
        layoutProcessFlower_petal_of_lt hn s hfin (by dsimp; omega), hc, normPetal_eq_iff]
      exact ⟨by ring, rfl⟩)
    (by
      rw [ClosedFlower.patch_cb, finNext_last (by omega),
        layoutProcessFlower_petal_of_lt hn s hfin (by dsimp; omega), layoutPetal_zero])
  rw [ClosedFlower.schwarzian_def]
  linarith [show (0 : ℝ) < 1 / (Real.sqrt 3 * Real.sqrt r) by positivity]

/-- **Repaired Theorem 4.1**: given `n ≥ 4` and admissible input parameters
`s₁, …, s_{n-3} < 1` such that `c_{n-2}` is not tangent to `C` at `∞`, the Layout Process
produces a normalized closed `n`-flower matching `s₁, …, s_{n-3}` with `s_{n-1} < 1`
automatically; it is admissible iff both `s₀ < 1` and `s_{n-2} < 1`. -/
theorem theorem_LP_repaired {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n - 3 → s j < 1)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞) :
    let F := layoutProcessFlower hn s hfin
    F.IsNormalized ∧
      (∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ n - 3 → F.schwarzian i = s i.1) ∧
      F.schwarzian ⟨n - 1, by omega⟩ < 1 ∧
      (F.IsAdmissible ↔ F.schwarzian ⟨0, by omega⟩ < 1 ∧ F.schwarzian ⟨n - 2, by omega⟩ < 1) := by
  intro F
  refine ⟨layoutProcessFlower_isNormalized hn s hfin,
    fun i h1 h2 ↦ layoutProcessFlower_schwarzian_input hn s hfin h1 h2,
    layoutProcessFlower_schwarzian_last_lt_one hn s hfin, ⟨fun hAdm ↦ ⟨hAdm _, hAdm _⟩, ?_⟩⟩
  rintro ⟨h0, hpen⟩ i
  by_cases hi0 : i.1 = 0
  · exact (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ h0
  · by_cases hipen : i.1 = n - 2
    · exact (Fin.ext hipen : i = ⟨n - 2, by omega⟩) ▸ hpen
    · by_cases hilast : i.1 = n - 1
      · exact (Fin.ext hilast : i = ⟨n - 1, by omega⟩) ▸
          layoutProcessFlower_schwarzian_last_lt_one hn s hfin
      · rw [layoutProcessFlower_schwarzian_input hn s hfin (by omega) (by omega)]
        exact hs i.1 (by omega) (by omega)

private lemma layoutProcessFlower_schwarzian_zero {n : ℕ} (hn : 4 ≤ n) (s : ℕ → ℝ)
    (hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s (n - 2)) ≠ ∞)
    {t r : ℝ} (hr : 0 < r) (hc : layoutPetal s (n - 2) = normPetal t r hr) :
    (layoutProcessFlower hn s hfin).schwarzian ⟨0, by omega⟩ =
      1 - (t + 2 * Real.sqrt r) / (2 * Real.sqrt 3) := by
  have hcb : (((layoutProcessFlower hn s hfin).patch ⟨0, by omega⟩).flip).cb =
      normPetal (t + 2 * Real.sqrt r) 1 zero_lt_one := by
    rw [flip_patch_zero_cb]; exact layoutProcessFlower_petal_last hn s hfin hr hc
  have h := sit1_intrinsicSchwarzian
    (flip_patch_zero_faceF (layoutProcessFlower_isNormalized hn s hfin)) hcb
  rwa [GeometricPatch.intrinsicSchwarzian_flip, ← ClosedFlower.schwarzian_def] at h

private lemma tangencyPoint_ne_infty_of_eq_normPetal {D : GeneralizedDisc}
    (hC : normCenter.AreTangent D) {t r : ℝ} (hr : 0 < r) (hD : D = normPetal t r hr) :
    GeneralizedDisc.tangencyPoint hC ≠ ∞ := by
  subst hD; rw [tangencyPoint_normCenter_normPetal]; simp

/-- **Erratum #1, Counterexample 1 (boundary coincidence `s₀ = 1`)**: for `n = 5`,
`s₁ = 1 - 1 / (2 √3) < 1`, `s₂ = 1 - 1 / √3 < 1`, `c₃ = normPetal (-4) 4` is not tangent to `C`
at `∞`, and `s₀ = 1` (so `¬(s₀ > 1)`), yet `c₄ = c₁` and admissibility fails. -/
theorem theorem_LP_counterexample_boundary_coincidence :
    let s : ℕ → ℝ := fun k ↦ if k = 1 then 1 - 1 / (2 * Real.sqrt 3) else 1 - 1 / Real.sqrt 3
    (∀ j : ℕ, 1 ≤ j → j ≤ 2 → s j < 1) ∧
    ∃ hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s 3) ≠ ∞,
      let F := layoutProcessFlower (n := 5) (by omega) s hfin
      layoutPetal s 3 = normPetal (-4) 4 (by norm_num) ∧ F.schwarzian ⟨0, by omega⟩ = 1 ∧
      ¬(1 < F.schwarzian ⟨0, by omega⟩) ∧ F.petal ⟨4, by omega⟩ = F.petal ⟨1, by omega⟩ ∧
      ¬F.IsAdmissible := by
  intro s; have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs_lt : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → s j < 1 := fun j _ _ ↦ by
    dsimp [s]; split_ifs <;> linarith [show (0 : ℝ) < 1 / (2 * Real.sqrt 3) by positivity,
      show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
  have hc2 : layoutPetal s 2 = normPetal 4 4 (by norm_num) := by
    rw [layoutPetal_succ_succ, show layoutTriple s 0 = sit2Face from rfl,
      sit2_patchOfFaceAndSchwarzian_cb (by dsimp [s]; simp only [sub_sub_cancel]; positivity),
      normPetal_eq_iff]; dsimp [s]; simp only [sub_sub_cancel]
    exact ⟨by field_simp [h3]; ring, by field_simp [h3]; nlinarith [h3sq]⟩
  have hT1 : layoutTriple s 1 = sit34Face 4 1 4 zero_lt_one (by norm_num) 1 (by norm_num) :=
    TangentTriple.ext (hc2.trans (sit34Face_d0 ..).symm)
      ((layoutTriple_d1 s 1).trans (sit34Face_d1 ..).symm) (by
        rw [layoutTriple_d2, layoutPetal_one, sit34Face_d2, normC1_def, normPetal_eq_iff]
        exact ⟨by rw [one_mul, h4]; ring, rfl⟩)
  have hc3 : layoutPetal s 3 = normPetal (-4) 4 (by norm_num) := by
    have hs2 : s 2 = 1 - 1 / Real.sqrt 3 := by simp [s]
    have hden : Real.sqrt 3 * (1 - s 2) - 1 * Real.sqrt (4 / 1) ≠ 0 := by
      rw [hs2, sub_sub_cancel, div_one, h4, one_mul, mul_one_div_cancel h3]; norm_num
    rw [layoutPetal_succ_succ, hT1, sit34_patchOfFaceAndSchwarzian_cb_ball _ _ _ _ _ _ _ _ hden,
      normPetal_eq_iff, hs2, sub_sub_cancel, div_one, h4, Real.sqrt_one, one_mul,
      mul_one_div_cancel h3]; constructor <;> norm_num
  have hfin := tangencyPoint_ne_infty_of_eq_normPetal (layoutPetal_tangCenter s 3) (by norm_num) hc3
  have hs0 : (layoutProcessFlower (n := 5) (by omega) s hfin).schwarzian ⟨0, by omega⟩ = 1 := by
    rw [layoutProcessFlower_schwarzian_zero (n := 5) (by omega) s hfin (by norm_num) hc3, h4]
    norm_num
  refine ⟨hs_lt, hfin, hc3, hs0, by linarith, ?_, fun hAdm ↦ by linarith [hAdm ⟨0, by omega⟩]⟩
  rw [layoutProcessFlower_petal_last (n := 5) (by omega) s hfin (by norm_num) hc3,
    layoutProcessFlower_petal_of_lt (n := 5) (by omega) s hfin (i := ⟨1, by omega⟩)
      (by dsimp; omega), layoutPetal_one, normC1_def, h4, normPetal_eq_iff]; norm_num

/-- **Erratum #1, Counterexample 2 (penultimate overlap `s₃ > 1`)**: for `n = 5`, `s₁ = 0 < 1`,
`s₂ = 5 / 6 < 1`, `c₃ = normPetal (-2 / √3) 4` is not tangent to `C` at `∞`, and
`s₀ = 4 / 3 - 2 / √3 < 1`, yet `s₃ = 3 - 2 / √3 > 1`, so admissibility fails. -/
theorem theorem_LP_counterexample_penultimate_overlap :
    let s : ℕ → ℝ := fun k ↦ if k = 1 then 0 else 5 / 6
    (∀ j : ℕ, 1 ≤ j → j ≤ 2 → s j < 1) ∧
    ∃ hfin : GeneralizedDisc.tangencyPoint (layoutPetal_tangCenter s 3) ≠ ∞,
      let F := layoutProcessFlower (n := 5) (by omega) s hfin
      layoutPetal s 3 = normPetal (-2 / Real.sqrt 3) 4 (by norm_num) ∧
      F.schwarzian ⟨0, by omega⟩ = 4 / 3 - 2 / Real.sqrt 3 ∧ F.schwarzian ⟨0, by omega⟩ < 1 ∧
      F.schwarzian ⟨3, by omega⟩ = 3 - 2 / Real.sqrt 3 ∧ 1 < F.schwarzian ⟨3, by omega⟩ ∧
      ¬F.IsAdmissible := by
  intro s; have h3 : 0 < Real.sqrt 3 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h13 : Real.sqrt (1 / 3) = 1 / Real.sqrt 3 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hs_lt : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → s j < 1 := fun j _ _ ↦ by dsimp [s]; split_ifs <;> norm_num
  have hc2 : layoutPetal s 2 = normPetal (2 / Real.sqrt 3) (1 / 3) (by norm_num) := by
    rw [layoutPetal_succ_succ, show layoutTriple s 0 = sit2Face from rfl,
      sit2_patchOfFaceAndSchwarzian_cb (by dsimp [s]; norm_num), normPetal_eq_iff]
    dsimp [s]; constructor <;> ring
  have hT1 : layoutTriple s 1 =
      sit34Face (2 / Real.sqrt 3) 1 (1 / 3) zero_lt_one (by norm_num) 1 (by norm_num) :=
    TangentTriple.ext (hc2.trans (sit34Face_d0 ..).symm)
      ((layoutTriple_d1 s 1).trans (sit34Face_d1 ..).symm) (by
        rw [layoutTriple_d2, layoutPetal_one, sit34Face_d2, normC1_def, normPetal_eq_iff]
        exact ⟨by rw [one_mul, h13]; ring, rfl⟩)
  have hc3 : layoutPetal s 3 = normPetal (-2 / Real.sqrt 3) 4 (by norm_num) := by
    have hs2 : s 2 = 5 / 6 := by simp [s]
    have hden_eq :
        Real.sqrt 3 * (1 - s 2) - 1 * Real.sqrt (1 / 3 / 1) = -1 / (2 * Real.sqrt 3) := by
      rw [hs2, div_one, h13, one_mul]; field_simp [h3.ne']; nlinarith [h3sq]
    have hden : Real.sqrt 3 * (1 - s 2) - 1 * Real.sqrt (1 / 3 / 1) ≠ 0 := by
      rw [hden_eq]; exact div_ne_zero (by norm_num) (by positivity)
    rw [layoutPetal_succ_succ, hT1, sit34_patchOfFaceAndSchwarzian_cb_ball _ _ _ _ _ _ _ _ hden,
      normPetal_eq_iff, hden_eq, hs2, h13, Real.sqrt_one]
    refine ⟨by field_simp [h3.ne']; nlinarith [h3sq], ?_⟩
    rw [show Real.sqrt 3 * (1 - 5 / 6) / (1 / Real.sqrt 3) - 1 / 1 = -1 / 2 by
      field_simp [h3.ne']; nlinarith [h3sq]]; norm_num
  have hfin := tangencyPoint_ne_infty_of_eq_normPetal (layoutPetal_tangCenter s 3) (by norm_num) hc3
  set F := layoutProcessFlower (n := 5) (by omega) s hfin
  have hs0 : F.schwarzian ⟨0, by omega⟩ = 4 / 3 - 2 / Real.sqrt 3 := by
    rw [layoutProcessFlower_schwarzian_zero (n := 5) (by omega) s hfin (by norm_num) hc3, h4]
    field_simp [h3.ne']; nlinarith [h3sq]
  have hs0_lt : F.schwarzian ⟨0, by omega⟩ < 1 := by
    rw [hs0]; have : 1 / 3 < 2 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ (by norm_num) h3]; nlinarith [h3sq]
    linarith
  have hs3 : F.schwarzian ⟨3, by omega⟩ = 3 - 2 / Real.sqrt 3 := by
    have hF3 : (F.patch ⟨3, by omega⟩).faceF =
        sit34Face (-2 / Real.sqrt 3) (1 / 3) 4 (by norm_num) (by norm_num) (-1) (by norm_num) := by
      apply TangentTriple.ext
      · rw [GeometricPatch.faceF_d0, ClosedFlower.patch_cv, sit34Face_d0,
          layoutProcessFlower_petal_of_lt (n := 5) (by omega) s hfin (i := ⟨3, by omega⟩)
            (by dsimp; omega)]; exact hc3
      · rw [GeometricPatch.faceF_d1, ClosedFlower.patch_cw, sit34Face_d1]
        exact (layoutProcessFlower_isNormalized (n := 5) (by omega) s hfin).1
      · rw [GeometricPatch.faceF_d2, ClosedFlower.patch_ca,
          finPrev_of_pos (by omega : 3 ≤ 5) (by omega) (by omega),
          layoutProcessFlower_petal_of_lt (n := 5) (by omega) s hfin (i := ⟨2, by omega⟩)
            (by dsimp; omega), hc2, sit34Face_d2, normPetal_eq_iff]
        exact ⟨by rw [Real.sqrt_mul (by norm_num), h13, h4]; field_simp [h3.ne']; ring, rfl⟩
    have hcb3 : (F.patch ⟨3, by omega⟩).cb =
        normPetal (-2 / Real.sqrt 3 + 2 * 1 * Real.sqrt (4 * 1)) 1 zero_lt_one := by
      rw [ClosedFlower.patch_cb, finNext_of_lt (by omega : 3 ≤ 5) (by omega : 3 + 1 < 5),
        layoutProcessFlower_petal_last (n := 5) (by omega) s hfin (by norm_num) hc3, mul_one,
        mul_one]
    have h3u := sit34_intrinsicSchwarzian (by norm_num) (by norm_num) zero_lt_one
      (by norm_num) (by norm_num) hF3 hcb3
    rw [div_one, h4, show (4 : ℝ) / (1 / 3) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      h4] at h3u
    rw [ClosedFlower.schwarzian_def]; field_simp [h3.ne'] at h3u ⊢; linarith
  have hs3_gt : 1 < F.schwarzian ⟨3, by omega⟩ := by
    rw [hs3]; have : 2 / Real.sqrt 3 < 2 := by rw [div_lt_iff₀ h3]; nlinarith [h3sq]
    linarith
  exact ⟨hs_lt, hfin, hc3, hs0, hs0_lt, hs3, hs3_gt, fun hAdm ↦ by linarith [hAdm ⟨3, by omega⟩]⟩

/-! ### Part 3: 3-Flowers, 4-Flowers, and 5- and 6-Flowers -/

/-- Canonical normalized 3-flower `{normCenter; normC0, normC1, normPetal 2 1}`. -/
def threeFlower : ClosedFlower 3 (le_refl 3) where
  center := normCenter; petal := ![normC0, normC1, normPetal 2 1 zero_lt_one]
  tangCenter i := by
    fin_cases i
    · exact normCenter_areTangent_normC0
    · simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
    · exact normCenter_areTangent_normPetal 2 zero_lt_one
  tangAdj i := by
    fin_cases i
    · exact normC0_areTangent_normC1
    · dsimp; rw [normC1_def]
      exact (normPetal_areTangent_iff 0 2 zero_lt_one zero_lt_one).mpr (by norm_num)
    · exact ((normC0_areTangent_normPetal_iff 2 zero_lt_one).mpr rfl).symm

private lemma not_areTangent_normLowerHalf (d₁ d₂ : ℝ) :
    ¬(normLowerHalf d₁).AreTangent (normLowerHalf d₂) := fun h ↦ by
  have h1 := h.inversiveProd_eq_one
  rw [GeneralizedDisc.inversiveProd_def, normLowerHalf_def, normLowerHalf_def] at h1
  simp [GeneralizedDisc.alpha_lowerHalfPlaneAt, GeneralizedDisc.beta_lowerHalfPlaneAt,
    RCLike.star_def] at h1; norm_num at h1

private lemma threeFlower_normalize_petal_two (F : ClosedFlower 3 (le_refl 3)) :
    F.normalize.petal ⟨2, by omega⟩ = normPetal 2 1 zero_lt_one ∨
      F.normalize.petal ⟨2, by omega⟩ = normPetal (-2) 1 zero_lt_one := by
  have hC := F.normalize.tangCenter ⟨2, by omega⟩; rw [F.normalize_isNormalized.1] at hC
  have h20 : normC0.AreTangent (F.normalize.petal ⟨2, by omega⟩) := by
    have h := (F.normalize.tangAdj ⟨2, by omega⟩).symm
    rwa [finNext_last (le_refl 3), F.normalize_isNormalized.2.1] at h
  have hfin : GeneralizedDisc.tangencyPoint hC ≠ ∞ := fun hinf ↦ by
    obtain ⟨d, ⟨_, hd⟩, _⟩ := normLowerHalf_eq_of_areTangent_normCenter hC hinf
    rw [normC0_eq_normLowerHalf] at h20; exact not_areTangent_normLowerHalf (-2) d (hd ▸ h20)
  obtain ⟨t, r, hr, hp⟩ := normPetal_eq_of_areTangent_normCenter hC hfin
  obtain rfl : r = 1 := (normC0_areTangent_normPetal_iff t hr).mp (hp ▸ h20)
  have h12 : normC1.AreTangent (normPetal t 1 hr) := by
    have h := F.normalize.tangAdj ⟨1, by omega⟩
    rwa [finNext_of_lt (le_refl 3) (by omega : 1 + 1 < 3), F.normalize_isNormalized.2.2, hp] at h
  have hsq : t ^ 2 = 2 ^ 2 := by rw [normC1_def, normPetal_areTangent_iff] at h12; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> [left; right] <;> exact hp

private lemma threeFlower_schwarzian_of_petal_two {F : ClosedFlower 3 (le_refl 3)} {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hp2 : F.normalize.petal ⟨2, by omega⟩ = normPetal (2 * σ) 1 zero_lt_one)
    (i : Fin 3) : F.schwarzian i = 1 - σ / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hσ0 : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  fin_cases i <;> dsimp only
  · have h := sit1_intrinsicSchwarzian (flip_patch_zero_faceF F.normalize_isNormalized)
      (by rw [flip_patch_zero_cb]; exact hp2)
    rw [GeometricPatch.intrinsicSchwarzian_flip, ← ClosedFlower.schwarzian_def,
      ClosedFlower.schwarzian_normalize_apply] at h; rw [h]; field_simp [h3]
  · have h := (sit2_intrinsicSchwarzian zero_lt_one (patch_one_faceF F.normalize_isNormalized)
      (by rw [ClosedFlower.patch_cb, finNext_of_lt (le_refl 3) (by omega : 1 + 1 < 3)]
          exact hp2)).1
    rw [← ClosedFlower.schwarzian_def, ClosedFlower.schwarzian_normalize_apply] at h
    field_simp [h3, hσ0] at h ⊢
    linear_combination -σ * h + (1 - F.schwarzian ⟨1, by omega⟩) * Real.sqrt 3 * hσ
  · have h := sit2_reverse_intrinsicSchwarzian (P := F.normalize.patch ⟨2, by omega⟩)
      (t := 2 * σ) (r := 1) (σ := σ) zero_lt_one hσ hp2 F.normalize_isNormalized.1 (by
        rw [ClosedFlower.patch_ca, finPrev_of_pos (le_refl 3) (by omega) (by omega),
          F.normalize_isNormalized.2.2, normC1_def, normPetal_eq_iff]
        exact ⟨by rw [Real.sqrt_one]; ring, rfl⟩)
      (by rw [ClosedFlower.patch_cb, finNext_last (le_refl 3)]; exact F.normalize_isNormalized.2.1)
    rw [← ClosedFlower.schwarzian_def, ClosedFlower.schwarzian_normalize_apply,
      Real.sqrt_one, mul_one] at h; linarith

/-- **Lemma 4.3**: every spoke of an admissible 3-flower has intrinsic
schwarzian `s = 1 - 1 / √3` and `u = 1 / √3`. -/
theorem lemma_3f {F : ClosedFlower 3 (le_refl 3)} (hF : F.IsAdmissible) (i : Fin 3) :
    F.schwarzian i = 1 - 1 / Real.sqrt 3 ∧ F.uParam i = 1 / Real.sqrt 3 := by
  rcases threeFlower_normalize_petal_two F with hp | hp
  · have hs := threeFlower_schwarzian_of_petal_two (σ := 1) (by norm_num) (by simpa using hp) i
    exact ⟨hs, by rw [ClosedFlower.uParam_def, hs]; ring⟩
  · exfalso
    have hs := threeFlower_schwarzian_of_petal_two (σ := -1) (by norm_num) (by simpa using hp) 0
    have h0 := hF 0; rw [hs, neg_div, sub_neg_eq_add] at h0
    linarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]

/-- Uniqueness of admissible 3-flowers up to `PSL(2, ℂ)`. -/
theorem threeFlower_unique_up_to_psl {F : ClosedFlower 3 (le_refl 3)} (hF : F.IsAdmissible) :
    ∃! m : PSL(2, ℂ), m • threeFlower = F := by
  have h3Adm : threeFlower.IsAdmissible := fun i ↦ by
    have h := threeFlower_schwarzian_of_petal_two (F := threeFlower) (σ := 1) (by norm_num) (by
      rw [ClosedFlower.normalize_eq_self_of_isNormalized threeFlower ⟨rfl, rfl, rfl⟩]
      simp [threeFlower]) i
    rw [h]; linarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
  exact ClosedFlower.existsUnique_psl_smul_of_schwarzian_eq
    (funext fun i ↦ (lemma_3f hF i).1.trans (lemma_3f h3Adm i).1.symm)

/-- Extraneous tangency (`§4.4.1`): if non-adjacent neighbors `c_{j-1}` and `c_{j+1}` around an
admissible spoke `j` are externally tangent, then `s_j = 1 - 1 / √3` and `u_j = 1 / √3`. -/
theorem extraneous_tangency_schwarzian {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn} {j : Fin n}
    (hj : F.schwarzian j < 1)
    (htang : (F.petal (finPrev hn j)).AreTangent (F.petal (finNext hn j))) :
    F.schwarzian j = 1 - 1 / Real.sqrt 3 ∧ F.uParam j = 1 / Real.sqrt 3 := by
  let G : ClosedFlower 3 (le_refl 3) :=
    { center := F.center, petal := ![F.petal (finPrev hn j), F.petal j, F.petal (finNext hn j)]
      tangCenter := fun i ↦ by fin_cases i <;> exact F.tangCenter _
      tangAdj := fun i ↦ by
        fin_cases i
        · dsimp only; change (F.petal (finPrev hn j)).AreTangent (F.petal j)
          simpa only [finNext_finPrev] using F.tangAdj (finPrev hn j)
        · exact F.tangAdj j
        · exact htang.symm }
  have hG1 : G.schwarzian 1 = F.schwarzian j := by
    simp [ClosedFlower.schwarzian_def, show G.patch 1 = F.patch j by ext <;> rfl]
  have hGAdm : G.IsAdmissible := by
    rcases threeFlower_normalize_petal_two G with hp | hp
    · intro i
      rw [threeFlower_schwarzian_of_petal_two (σ := 1) (by norm_num) (by simpa using hp) i]
      linarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
    · exfalso
      have hs1 := threeFlower_schwarzian_of_petal_two (σ := -1) (by norm_num) (by simpa using hp) 1
      rw [hG1, neg_div, sub_neg_eq_add] at hs1
      linarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
  simpa [ClosedFlower.uParam_def, hG1] using lemma_3f hGAdm 1

/-- Normalized un-branched 4-flower parameterized by `u = u₁ > 0`. -/
def fourFlower (u : ℝ) (hu : 0 < u) : ClosedFlower 4 (by omega) where
  center := normCenter
  petal := ![normC0, normC1, normPetal (2 / (Real.sqrt 3 * u)) (1 / (3 * u ^ 2)) (by positivity),
    normPetal (4 / (Real.sqrt 3 * u)) 1 zero_lt_one]
  tangCenter i := by
    fin_cases i
    · exact normCenter_areTangent_normC0
    · simpa [normC1_def] using normCenter_areTangent_normPetal 0 zero_lt_one
    · exact normCenter_areTangent_normPetal _ (by positivity)
    · exact normCenter_areTangent_normPetal _ zero_lt_one
  tangAdj i := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i
    · exact normC0_areTangent_normC1
    · dsimp; rw [normC1_def]
      exact (normPetal_areTangent_iff _ _ zero_lt_one (by positivity)).mpr (by
        field_simp [h3, hu.ne']; rw [h3sq]; ring)
    · exact (normPetal_areTangent_iff _ _ (by positivity) zero_lt_one).mpr (by
        field_simp [h3, hu.ne']; ring_nf; rw [h3sq]; ring)
    · exact ((normC0_areTangent_normPetal_iff _ zero_lt_one).mpr rfl).symm

theorem fourFlower_isUnbranchedNormalized (u : ℝ) (hu : 0 < u) :
    (fourFlower u hu).IsUnbranchedNormalized := by
  refine ⟨⟨rfl, rfl, rfl⟩, ![0, 0, 2 / (Real.sqrt 3 * u), 4 / (Real.sqrt 3 * u)],
    ![1, 1, 1 / (3 * u ^ 2), 1],
    fun i _ ↦ by
      fin_cases i <;> first | exact zero_lt_one | (change 0 < 1 / (3 * u ^ 2); positivity),
    fun i hi ↦ by fin_cases i <;> simp [fourFlower, normC1_def] at hi ⊢,
    fun i j hi hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val,
          lt_self_iff_false, Nat.not_lt_zero, Nat.reduceLT] at hi hij ⊢ <;>
        first | positivity | exact div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

theorem normalize_eq_fourFlower {F : ClosedFlower 4 (by omega)} (hF : F.IsUnbranched) :
    F.normalize = fourFlower (F.uParam 1)
      ((ClosedFlower.isAdmissible_iff_uParam_pos F).mp hF.isAdmissible 1) := by
  set u := F.uParam 1
  have hu : 0 < u := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hF.isAdmissible 1
  obtain ⟨ht2, hr2⟩ : F.normTang 2 = 2 / (Real.sqrt 3 * u) ∧ F.normRad 2 = 1 / (3 * u ^ 2) :=
    ClosedFlower.normTang_two_of_isUnbranched hF
  have hsub2 : F.normTang 3 - F.normTang 2 = 2 * Real.sqrt (F.normRad 2 * F.normRad 3) :=
    ClosedFlower.normTang_succ_sub hF (j := 2) (by omega) (by omega)
  have hr3 : F.normRad 3 = 1 := ClosedFlower.normRad_last hF
  have ht3 : F.normTang 3 = 4 / (Real.sqrt 3 * u) := by
    rw [ht2, hr2, hr3, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hu.le] at hsub2
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3, hu.ne'] at hsub2 ⊢; linarith
  refine ClosedFlower.ext F.normalize_isNormalized.1 (funext fun i ↦ ?_)
  fin_cases i
  · exact F.normalize_isNormalized.2.1
  · exact F.normalize_isNormalized.2.2
  · simpa [fourFlower, ht2, hr2] using ClosedFlower.normalize_petal_eq_normPetal hF 2 (by decide)
  · simpa [fourFlower, ht3, hr3] using ClosedFlower.normalize_petal_eq_normPetal hF 3 (by decide)

/-- **Lemma 4.4, parameters**: every un-branched 4-flower has `u₀ = u₂`,
`u₁ = u₃`, and `u₁ * u₂ = 2 / 3`. -/
theorem lemma_4f_parameters {F : ClosedFlower 4 (by omega)} (hF : F.IsUnbranched) :
    F.uParam 0 = F.uParam 2 ∧ F.uParam 1 = F.uParam 3 ∧ F.uParam 1 * F.uParam 2 = 2 / 3 := by
  set u := F.uParam 1
  have hu : 0 < u := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hF.isAdmissible 1
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨ht2, hr2⟩ : F.normTang 2 = 2 / (Real.sqrt 3 * u) ∧ F.normRad 2 = 1 / (3 * u ^ 2) :=
    ClosedFlower.normTang_two_of_isUnbranched hF
  have hr1 : F.normRad 1 = 1 := ClosedFlower.normRad_one
  have hr3 : F.normRad 3 = 1 := ClosedFlower.normRad_last hF
  have hsr2 : Real.sqrt (F.normRad 2) = 1 / (Real.sqrt 3 * u) := by
    rw [hr2, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hu.le]
  have hu2 : F.uParam 2 = 2 / (3 * u) := by
    have h : F.uParam 2 = (Real.sqrt (F.normRad 2 / F.normRad 3) +
        Real.sqrt (F.normRad 2 / F.normRad 1)) / Real.sqrt 3 :=
      ClosedFlower.uParam_mid_of_isUnbranched hF (j := 2) (by omega) (by omega)
    rw [hr1, hr3, div_one, hsr2] at h; rw [h]; field_simp [h3, hu.ne']; rw [h3sq]; ring
  have hu3 : F.uParam 3 = u := by
    have h : F.uParam 3 = 1 / (Real.sqrt 3 * Real.sqrt (F.normRad 2)) :=
      ClosedFlower.uParam_last_of_isUnbranched hF
    rw [hsr2] at h; rw [h]; field_simp [h3, hu.ne']
  have hu0 : F.uParam 0 = 2 / (3 * u) := by
    have h : F.uParam 0 = F.normTang 3 / (2 * Real.sqrt 3) :=
      ClosedFlower.uParam_zero_of_isUnbranched hF
    have hsub : F.normTang 3 - F.normTang 2 = 2 * Real.sqrt (F.normRad 2 * F.normRad 3) :=
      ClosedFlower.normTang_succ_sub hF (j := 2) (by omega) (by omega)
    rw [ht2, hr3, mul_one, hsr2] at hsub
    have ht3 : F.normTang 3 = 4 / (Real.sqrt 3 * u) := by
      field_simp [h3, hu.ne'] at hsub ⊢; linarith
    rw [h, ht3]; field_simp [h3, hu.ne']; rw [h3sq]; ring
  refine ⟨hu0.trans hu2.symm, hu3.symm, ?_⟩; rw [hu2]; field_simp [hu.ne']

/-- **Lemma 4.4, univalence**: an un-branched 4-flower is univalent iff
`1 / √3 ≤ u₁ ≤ 2 / √3`. -/
theorem lemma_4f_univalent_iff {F : ClosedFlower 4 (by omega)} (hF : F.IsUnbranched) :
    F.IsUnivalent ↔ 1 / Real.sqrt 3 ≤ F.uParam 1 ∧ F.uParam 1 ≤ 2 / Real.sqrt 3 := by
  set u := F.uParam 1
  have hu : 0 < u := (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hF.isAdmissible 1
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← ClosedFlower.isUnivalent_normalize, normalize_eq_fourFlower hF]
  have h02 : Disjoint ((fourFlower u hu).petal 0).openDisc ((fourFlower u hu).petal 2).openDisc ↔
      1 / Real.sqrt 3 ≤ u := by
    change Disjoint normC0.openDisc
      (normPetal (2 / (Real.sqrt 3 * u)) (1 / (3 * u ^ 2)) (by positivity)).openDisc ↔ _
    rw [normC0_disjoint_normPetal_iff, div_le_one (by positivity), div_le_iff₀ h3]
    constructor <;> intro h <;> nlinarith [sq_nonneg (Real.sqrt 3 * u - 1), h3sq]
  have h13 : Disjoint ((fourFlower u hu).petal 1).openDisc ((fourFlower u hu).petal 3).openDisc ↔
      u ≤ 2 / Real.sqrt 3 := by
    change Disjoint normC1.openDisc (normPetal (4 / (Real.sqrt 3 * u)) 1 zero_lt_one).openDisc ↔ _
    rw [normC1_def, normPetal_disjoint_iff, sub_zero, mul_one, mul_one, le_div_iff₀ h3]
    have hsq : (4 / (Real.sqrt 3 * u)) ^ 2 = 16 / (3 * u ^ 2) := by
      rw [div_pow, mul_pow, h3sq]; norm_num
    rw [hsq, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith [sq_nonneg (Real.sqrt 3 * u - 2), h3sq]
  constructor
  · intro hU; exact ⟨h02.mp (hU 0 2 (by decide)), h13.mp (hU 1 3 (by decide))⟩
  · rintro ⟨hlo, hhi⟩ i j hij
    have ht (k : Fin 4) := ((fourFlower u hu).tangAdj k).disjoint
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
      first | exact (hij rfl).elim | exact h02.mpr hlo | exact (h02.mpr hlo).symm
            | exact h13.mpr hhi | exact (h13.mpr hhi).symm
            | exact ht 0 | exact (ht 0).symm | exact ht 1 | exact (ht 1).symm
            | exact ht 2 | exact (ht 2).symm | exact ht 3 | exact (ht 3).symm

private lemma normRad_two_three_of_isUnbranched {n : ℕ} {hn : 3 ≤ n} (hn5 : 5 ≤ n)
    {F : ClosedFlower n hn} (hU : F.IsUnbranched) :
    let u₁ := F.uParam ⟨1, by omega⟩; let u₂ := F.uParam ⟨2, by omega⟩
    0 < u₁ ∧ 0 < 3 * u₁ * u₂ - 1 ∧
      F.normTang ⟨2, by omega⟩ = 2 / (Real.sqrt 3 * u₁) ∧
      F.normRad ⟨2, by omega⟩ = 1 / (3 * u₁ ^ 2) ∧
      Real.sqrt (F.normRad ⟨2, by omega⟩) = 1 / (Real.sqrt 3 * u₁) ∧
      Real.sqrt (F.normRad ⟨3, by omega⟩) = 1 / (3 * u₁ * u₂ - 1) := by
  intro u₁ u₂
  have hu1_pos : 0 < u₁ :=
    (ClosedFlower.isAdmissible_iff_uParam_pos F).mp hU.isAdmissible ⟨1, by omega⟩
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨ht2, hr2⟩ := ClosedFlower.normTang_two_of_isUnbranched hU
  have hr2_pos : 0 < F.normRad ⟨2, by omega⟩ := ClosedFlower.normRad_pos hU _ (by dsimp; omega)
  have hr3_pos : 0 < F.normRad ⟨3, by omega⟩ := ClosedFlower.normRad_pos hU _ (by dsimp; omega)
  have hsr2 : Real.sqrt (F.normRad ⟨2, by omega⟩) = 1 / (Real.sqrt 3 * u₁) := by
    rw [hr2, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hu1_pos.le]
  have hu2_eq := ClosedFlower.uParam_mid_of_isUnbranched hU (j := 2) (by omega) (by omega)
  rw [show (⟨2 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ by ext; simp, ClosedFlower.normRad_one,
    div_one, Real.sqrt_div hr2_pos.le, hsr2] at hu2_eq
  have hinv_sr3 : 1 / Real.sqrt (F.normRad ⟨3, by omega⟩) = 3 * u₁ * u₂ - 1 := by
    have hsr3 : Real.sqrt (F.normRad ⟨3, by omega⟩) ≠ 0 := by positivity
    field_simp [h3.ne', hu1_pos.ne', hsr3] at hu2_eq ⊢; rw [h3sq] at hu2_eq; linarith
  have hC3_pos : 0 < 3 * u₁ * u₂ - 1 := by rw [← hinv_sr3]; positivity
  exact ⟨hu1_pos, hC3_pos, ht2, hr2, hsr2, by simpa using congr_arg Inv.inv hinv_sr3⟩

/-- Explicit 5-flower formulas (`§4.4.3`): radii, displacements, and `flowerU` completions. -/
theorem fiveFlower_formulas {F : ClosedFlower 5 (by omega)} (hF : F.IsUnbranchedNormalized) :
    let u₁ := F.uParam 1; let u₂ := F.uParam 2
    0 < 3 * u₁ * u₂ - 1 ∧ F.normRad 2 = 1 / (3 * u₁ ^ 2) ∧
      F.normRad 3 = 1 / (3 * u₁ * u₂ - 1) ^ 2 ∧
      F.normTang 3 - F.normTang 2 = 2 / (Real.sqrt 3 * u₁ * (3 * u₁ * u₂ - 1)) ∧
      F.normTang 4 - F.normTang 3 = 2 / (3 * u₁ * u₂ - 1) ∧
      F.uParam 3 = flowerU [u₁, u₂] ∧ F.uParam 4 = flowerU [u₂, F.uParam 3] ∧
      F.uParam 0 = flowerU [F.uParam 3, F.uParam 4] := by
  intro u₁ u₂; have hU := hF.isUnbranched
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hu1_pos, hC3_pos, ht2, hr2, hsr2, hsr3⟩ : 0 < u₁ ∧ 0 < 3 * u₁ * u₂ - 1 ∧
      F.normTang 2 = 2 / (Real.sqrt 3 * u₁) ∧ F.normRad 2 = 1 / (3 * u₁ ^ 2) ∧
      Real.sqrt (F.normRad 2) = 1 / (Real.sqrt 3 * u₁) ∧
      Real.sqrt (F.normRad 3) = 1 / (3 * u₁ * u₂ - 1) :=
    normRad_two_three_of_isUnbranched (le_refl 5) hU
  have hr4 : F.normRad 4 = 1 := ClosedFlower.normRad_last hU
  have hr2_pos : 0 < F.normRad 2 := ClosedFlower.normRad_pos hU 2 (by decide)
  have hr3_pos : 0 < F.normRad 3 := ClosedFlower.normRad_pos hU 3 (by decide)
  have hr3 : F.normRad 3 = 1 / (3 * u₁ * u₂ - 1) ^ 2 := by
    rw [← Real.sq_sqrt hr3_pos.le, hsr3, _root_.one_div_pow]
  have hd2 : F.normTang 3 - F.normTang 2 = 2 / (Real.sqrt 3 * u₁ * (3 * u₁ * u₂ - 1)) := by
    have h : F.normTang 3 - F.normTang 2 = 2 * Real.sqrt (F.normRad 2 * F.normRad 3) :=
      ClosedFlower.normTang_succ_sub hU (j := 2) (by omega) (by omega)
    rw [Real.sqrt_mul hr2_pos.le, hsr2, hsr3] at h; rw [h]
    field_simp [h3ne, hu1_pos.ne', hC3_pos.ne']
  have hd3 : F.normTang 4 - F.normTang 3 = 2 / (3 * u₁ * u₂ - 1) := by
    have h : F.normTang 4 - F.normTang 3 = 2 * Real.sqrt (F.normRad 3 * F.normRad 4) :=
      ClosedFlower.normTang_succ_sub hU (j := 3) (by omega) (by omega)
    rw [hr4, mul_one, hsr3] at h; rw [h]; ring
  have hu3 : F.uParam 3 = flowerU [u₁, u₂] := by
    have h : F.uParam 3 = (Real.sqrt (F.normRad 3 / F.normRad 4) +
        Real.sqrt (F.normRad 3 / F.normRad 2)) / Real.sqrt 3 :=
      ClosedFlower.uParam_mid_of_isUnbranched hU (j := 3) (by omega) (by omega)
    rw [hr4, div_one, Real.sqrt_div hr3_pos.le, hsr2, hsr3] at h
    rw [h, flowerU_two]; field_simp [h3ne, hu1_pos.ne', hC3_pos.ne']; ring
  have htail : flowerCTailPos [u₁, u₂] := by
    rw [flowerCTailPos_def]; intro k hk; simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp
    · rw [show ([u₁, u₂] : List ℝ).take 1 = [u₁] by rfl, flowerC_one]; positivity
    · rw [show ([u₁, u₂] : List ℝ).take 2 = [u₁, u₂] by rfl, flowerC_two]; exact hC3_pos
  have hu4 : F.uParam 4 = flowerU [u₂, F.uParam 3] := by
    have h : F.uParam 4 = 1 / (Real.sqrt 3 * Real.sqrt (F.normRad 3)) :=
      ClosedFlower.uParam_last_of_isUnbranched hU
    have hstep := flowerU_tail_append_flowerU_of_pos (xs := [u₁, u₂]) (by simp) htail
    simp only [List.tail_cons, List.cons_append, List.nil_append, flowerC_two] at hstep
    rw [h, hsr3, hu3, hstep]; field_simp [h3ne, hC3_pos.ne']
  have hu0 : F.uParam 0 = flowerU [F.uParam 3, F.uParam 4] := by
    have h : F.uParam 0 = F.normTang 4 / (2 * Real.sqrt 3) :=
      ClosedFlower.uParam_zero_of_isUnbranched hU
    have hstep := flowerU_tail_tail_append_two (xs := [u₁, u₂]) (by simp) htail
    simp only [List.tail_cons, List.cons_append, List.nil_append, flowerC_one, flowerC_two] at hstep
    rw [show flowerU [u₂, flowerU [u₁, u₂]] = F.uParam 4 by rw [← hu3, ← hu4], ← hu3] at hstep
    rw [h, hstep, show F.normTang 4 = F.normTang 2 + (F.normTang 3 - F.normTang 2) +
      (F.normTang 4 - F.normTang 3) by ring, hd2, hd3, ht2]
    set D3 := 3 * u₁ * u₂ - 1 with hD3; have hD3_ne : D3 ≠ 0 := hC3_pos.ne'
    field_simp; rw [hD3]; linear_combination -u₁ * u₂ * h3sq
  exact ⟨hC3_pos, hr2, hr3, hd2, hd3, hu3, hu4, hu0⟩

/-- Explicit 6-flower formulas (`§4.4.4`): positivity constraints, radius `r₄`, and `flowerU`
completions. -/
theorem sixFlower_formulas {F : ClosedFlower 6 (by omega)} (hF : F.IsUnbranchedNormalized) :
    let u₁ := F.uParam 1; let u₂ := F.uParam 2; let u₃ := F.uParam 3
    0 < 3 * u₁ * u₂ - 1 ∧ 0 < 3 * u₁ * u₂ * u₃ - u₁ - u₃ ∧
      F.normRad 4 = 1 / (3 * (3 * u₁ * u₂ * u₃ - u₁ - u₃) ^ 2) ∧
      F.uParam 4 = flowerU [u₁, u₂, u₃] ∧ F.uParam 5 = flowerU [u₂, u₃, F.uParam 4] ∧
      F.uParam 0 = flowerU [u₃, F.uParam 4, F.uParam 5] := by
  intro u₁ u₂ u₃; have hU := hF.isUnbranched
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hu1_pos, hC3_pos, ht2, _, hsr2, hsr3⟩ : 0 < u₁ ∧ 0 < 3 * u₁ * u₂ - 1 ∧
      F.normTang 2 = 2 / (Real.sqrt 3 * u₁) ∧ F.normRad 2 = 1 / (3 * u₁ ^ 2) ∧
      Real.sqrt (F.normRad 2) = 1 / (Real.sqrt 3 * u₁) ∧
      Real.sqrt (F.normRad 3) = 1 / (3 * u₁ * u₂ - 1) :=
    normRad_two_three_of_isUnbranched (by omega : 5 ≤ 6) hU
  have hr5 : F.normRad 5 = 1 := ClosedFlower.normRad_last hU
  have hr2_pos : 0 < F.normRad 2 := ClosedFlower.normRad_pos hU 2 (by decide)
  have hr3_pos : 0 < F.normRad 3 := ClosedFlower.normRad_pos hU 3 (by decide)
  have hr4_pos : 0 < F.normRad 4 := ClosedFlower.normRad_pos hU 4 (by decide)
  have hu3_eq : u₃ = (Real.sqrt (F.normRad 3 / F.normRad 4) +
      Real.sqrt (F.normRad 3 / F.normRad 2)) / Real.sqrt 3 :=
    ClosedFlower.uParam_mid_of_isUnbranched hU (j := 3) (by omega) (by omega)
  rw [Real.sqrt_div hr3_pos.le, Real.sqrt_div hr3_pos.le, hsr2, hsr3] at hu3_eq
  have hinv_sr4 : 1 / Real.sqrt (F.normRad 4) = Real.sqrt 3 * (3 * u₁ * u₂ * u₃ - u₁ - u₃) := by
    have hsr4 : Real.sqrt (F.normRad 4) ≠ 0 := by positivity
    field_simp at hu3_eq ⊢; linear_combination -hu3_eq
  have hC4_pos : 0 < 3 * u₁ * u₂ * u₃ - u₁ - u₃ :=
    (mul_pos_iff_of_pos_left h3).mp (by rw [← hinv_sr4]; positivity)
  have hsr4 : Real.sqrt (F.normRad 4) = 1 / (Real.sqrt 3 * (3 * u₁ * u₂ * u₃ - u₁ - u₃)) := by
    simpa using congr_arg Inv.inv hinv_sr4
  have hr4 : F.normRad 4 = 1 / (3 * (3 * u₁ * u₂ * u₃ - u₁ - u₃) ^ 2) := by
    rw [← Real.sq_sqrt hr4_pos.le, hsr4, _root_.one_div_pow, mul_pow, h3sq]
  have hu4 : F.uParam 4 = flowerU [u₁, u₂, u₃] := by
    have h : F.uParam 4 = (Real.sqrt (F.normRad 4 / F.normRad 5) +
        Real.sqrt (F.normRad 4 / F.normRad 3)) / Real.sqrt 3 :=
      ClosedFlower.uParam_mid_of_isUnbranched hU (j := 4) (by omega) (by omega)
    rw [hr5, div_one, Real.sqrt_div hr4_pos.le, hsr3, hsr4] at h
    rw [h, flowerU_three]; field_simp; rw [h3sq]; ring
  have htail : flowerCTailPos [u₁, u₂, u₃] := by
    rw [flowerCTailPos_def]; intro k hk; simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simp
    · rw [show ([u₁, u₂, u₃] : List ℝ).take 1 = [u₁] by rfl, flowerC_one]; positivity
    · rw [show ([u₁, u₂, u₃] : List ℝ).take 2 = [u₁, u₂] by rfl, flowerC_two]; exact hC3_pos
    · rw [show ([u₁, u₂, u₃] : List ℝ).take 3 = [u₁, u₂, u₃] by rfl, flowerC_three]
      exact mul_pos h3 hC4_pos
  have hu5 : F.uParam 5 = flowerU [u₂, u₃, F.uParam 4] := by
    have h : F.uParam 5 = 1 / (Real.sqrt 3 * Real.sqrt (F.normRad 4)) :=
      ClosedFlower.uParam_last_of_isUnbranched hU
    have hstep := flowerU_tail_append_flowerU_of_pos (xs := [u₁, u₂, u₃]) (by simp) htail
    simp only [List.tail_cons, List.cons_append, List.nil_append, flowerC_three] at hstep
    rw [h, hsr4, hu4, hstep]; field_simp
  have hu0 : F.uParam 0 = flowerU [u₃, F.uParam 4, F.uParam 5] := by
    have h : F.uParam 0 = F.normTang 5 / (2 * Real.sqrt 3) :=
      ClosedFlower.uParam_zero_of_isUnbranched hU
    have hstep := flowerU_tail_tail_append_two (xs := [u₁, u₂, u₃]) (by simp) htail
    simp only [List.tail_cons, List.cons_append, List.nil_append, flowerC_two, flowerC_three]
      at hstep
    rw [show flowerU [u₂, u₃, flowerU [u₁, u₂, u₃]] = F.uParam 5 by rw [← hu4, ← hu5],
      ← hu4] at hstep
    have hd2 : F.normTang 3 - F.normTang 2 = 2 * Real.sqrt (F.normRad 2 * F.normRad 3) :=
      ClosedFlower.normTang_succ_sub hU (j := 2) (by omega) (by omega)
    have hd3 : F.normTang 4 - F.normTang 3 = 2 * Real.sqrt (F.normRad 3 * F.normRad 4) :=
      ClosedFlower.normTang_succ_sub hU (j := 3) (by omega) (by omega)
    have hd4 : F.normTang 5 - F.normTang 4 = 2 * Real.sqrt (F.normRad 4 * F.normRad 5) :=
      ClosedFlower.normTang_succ_sub hU (j := 4) (by omega) (by omega)
    rw [Real.sqrt_mul hr2_pos.le, hsr2, hsr3] at hd2
    rw [Real.sqrt_mul hr3_pos.le, hsr3, hsr4] at hd3; rw [hr5, mul_one, hsr4] at hd4
    rw [h, hstep, show F.normTang 5 = F.normTang 2 + (F.normTang 3 - F.normTang 2) +
      (F.normTang 4 - F.normTang 3) + (F.normTang 5 - F.normTang 4) by ring, hd2, hd3, hd4, ht2]
    set D3 := 3 * u₁ * u₂ - 1 with hD3; set D4 := 3 * u₁ * u₂ * u₃ - u₁ - u₃ with hD4
    have hD3_ne : D3 ≠ 0 := hC3_pos.ne'; have hD4_ne : D4 ≠ 0 := hC4_pos.ne'
    field_simp; rw [hD3, hD4]; ring
  exact ⟨hC3_pos, hC4_pos, hr4, hu4, hu5, hu0⟩

end Papers.arxiv_2503_06334
