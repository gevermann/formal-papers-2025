module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Papers.arxiv_2512_13519.SchottkyPingPong
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Purely Hyperbolic and Torsion-Free Structure of `schottkyGroup`

Using cyclic reduction in `FreeGroup ℕ`, Brouwer's 1D fixed-point theorem
(`exists_mem_Icc_isFixedPt_of_mapsTo`) on the closed real ping-pong intervals `schottkyPingIcc`,
and trace conjugation invariance, this module proves that every nontrivial element of
`schottkyGroup ≤ PSL(2, ℝ)` is hyperbolic (`2 < |A.trace|`, `A.IsHyperbolic`), ruling out
parabolic elements, elliptic elements, fixed points in `ℍ`, and nontrivial torsion.
-/

public section

noncomputable section

open Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (IsParabolic isParabolic_conj_iff isParabolic_mk_iff
  mk_eq_mk_iff not_isParabolic_one)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_one_apply)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

private def realMobius (A : SL(2, ℝ)) (x : ℝ) : ℝ :=
  (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)

private def evalSL (L : List (ℕ × Bool)) : SL(2, ℝ) :=
  (L.map schottkyLetterSL).prod

private theorem evalSL_mk (L : List (ℕ × Bool)) :
    (evalSL L : PSL(2, ℝ)) = schottkyEvalWord L := by
  induction L with
  | nil => simp [evalSL]
  | cons l L ih =>
    simp [evalSL, QuotientGroup.mk_mul, ← ih, ← schottkyLetterGen_def]

private theorem evalSL_invRev (L : List (ℕ × Bool)) :
    evalSL (FreeGroup.invRev L) = (evalSL L)⁻¹ := by
  induction L with
  | nil => simp [evalSL]
  | cons l L ih =>
    have hsingle : FreeGroup.invRev [l] = [schottkyInvLetter l] := by
      simp [FreeGroup.invRev, schottkyInvLetter_def]
    rw [FreeGroup.invRev_cons, evalSL, List.map_append, List.prod_append, hsingle,
      List.map_singleton, List.prod_singleton, schottkyLetterSL_inv]
    change evalSL (FreeGroup.invRev L) * (schottkyLetterSL l)⁻¹ =
      (schottkyLetterSL l * evalSL L)⁻¹
    rw [ih, _root_.mul_inv_rev]

private theorem realMobius_letter_mem_pingIoo (l : ℕ × Bool) {x : ℝ}
    (hx : schottkyLetterRadius l < |x - schottkyLetterCenter (schottkyInvLetter l)|) :
    schottkyLetterSL l 1 0 * x + schottkyLetterSL l 1 1 ≠ 0 ∧
      ((schottkyLetterSL l : PSL(2, ℝ)) • (x : OnePoint ℝ)) =
        ((realMobius (schottkyLetterSL l) x : ℝ) : OnePoint ℝ) ∧
      realMobius (schottkyLetterSL l) x ∈ schottkyPingIoo l := by
  have hp := schottkyParam_pos l.1
  have hrad := schottkyLetterRadius_pos l
  have hne_c : x - schottkyLetterCenter (schottkyInvLetter l) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hx
    linarith
  have hden : schottkyLetterSL l 1 0 * x + schottkyLetterSL l 1 1 ≠ 0 := by
    rcases l with ⟨n, b⟩
    cases b
    · rw [schottkyLetterSL_false, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, hMat_one_zero, hMat_zero_zero]
      rw [schottkyInvLetter_mk, Bool.not_false, schottkyLetterCenter_true] at hne_c
      have hs : schottkyParam n ^ 2 + 1 ≠ 0 := by positivity
      have heq : -(1 / schottkyParam n) * x +
            (3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1)) =
          -(x - (3 * schottkyParam n +
            2 * schottkyParam n ^ 2 / (schottkyParam n ^ 2 + 1))) / schottkyParam n := by
        field_simp [hp.ne', hs]
        ring
      rw [heq]
      exact div_ne_zero (neg_ne_zero.mpr hne_c) hp.ne'
    · rw [schottkyLetterSL_true, hMat_one_zero, hMat_one_one]
      rw [schottkyInvLetter_mk, Bool.not_true, schottkyLetterCenter_false] at hne_c
      have heq : 1 / schottkyParam n * x + (schottkyParam n ^ 2 + 1) / schottkyParam n =
          (x - -(schottkyParam n ^ 2 + 1)) / schottkyParam n := by
        field_simp [hp.ne']
        ring
      rw [heq]
      exact div_ne_zero hne_c hp.ne'
  have hdiff : realMobius (schottkyLetterSL l) x - schottkyLetterCenter l =
      -(schottkyLetterRadius l ^ 2) / (x - schottkyLetterCenter (schottkyInvLetter l)) := by
    rcases l with ⟨n, b⟩
    have hs : schottkyParam n ^ 2 + 1 ≠ 0 := by positivity
    cases b
    · rw [realMobius, schottkyLetterSL_false, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hMat_one_one, hMat_zero_one, hMat_one_zero, hMat_zero_zero]
      rw [schottkyInvLetter_mk, Bool.not_false, schottkyLetterCenter_true] at hne_c
      rw [schottkyLetterCenter_false, schottkyLetterRadius_def, schottkyInvLetter_mk,
        Bool.not_false, schottkyLetterCenter_true]
      dsimp only
      have hden' : -(1 / schottkyParam n) * x +
          (3 + 2 * schottkyParam n / (schottkyParam n ^ 2 + 1)) ≠ 0 := by
        simpa [schottkyLetterSL_false] using hden
      rw [div_sub' hden', div_eq_div_iff hden' hne_c]
      field_simp [hp.ne', hs]
      ring
    · rw [realMobius, schottkyLetterSL_true, hMat_zero_zero, hMat_zero_one, hMat_one_zero,
        hMat_one_one]
      rw [schottkyInvLetter_mk, Bool.not_true, schottkyLetterCenter_false] at hne_c
      rw [schottkyLetterCenter_true, schottkyLetterRadius_def, schottkyInvLetter_mk,
        Bool.not_true, schottkyLetterCenter_false]
      dsimp only
      have hden' : 1 / schottkyParam n * x + (schottkyParam n ^ 2 + 1) / schottkyParam n ≠ 0 := by
        simpa [schottkyLetterSL_true] using hden
      rw [div_sub' hden', div_eq_div_iff hden' hne_c]
      field_simp [hp.ne', hs]
      ring
  have habs : |realMobius (schottkyLetterSL l) x - schottkyLetterCenter l| <
      schottkyLetterRadius l := by
    rw [hdiff, abs_div, abs_neg, abs_pow, abs_of_pos hrad]
    rw [div_lt_iff₀ (lt_trans hrad hx)]
    nlinarith
  refine ⟨hden, mk_smul_coe_eq_div hden, ?_⟩
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private theorem realMobius_mul {A B : SL(2, ℝ)} {x : ℝ}
    (hB : B 1 0 * x + B 1 1 ≠ 0) (hA : A 1 0 * realMobius B x + A 1 1 ≠ 0) :
    (A * B) 1 0 * x + (A * B) 1 1 ≠ 0 ∧
      realMobius (A * B) x = realMobius A (realMobius B x) := by
  have hden_eq : (A * B) 1 0 * x + (A * B) 1 1 =
      (B 1 0 * x + B 1 1) * (A 1 0 * realMobius B x + A 1 1) := by
    simp only [realMobius, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hB]
    ring
  have hnum_eq : (A * B) 0 0 * x + (A * B) 0 1 =
      (B 1 0 * x + B 1 1) * (A 0 0 * realMobius B x + A 0 1) := by
    simp only [realMobius, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hB]
    ring
  refine ⟨?_, ?_⟩
  · rw [hden_eq]
    exact mul_ne_zero hB hA
  · simp only [realMobius, hnum_eq, hden_eq]
    rw [mul_div_mul_left _ _ hB]

private theorem evalSL_real_maps {L : List (ℕ × Bool)} (hne : L ≠ [])
    (hred : FreeGroup.IsReduced L) {h l_last : ℕ × Bool}
    (hh : L.head? = Option.some h) (hlast : L.getLast? = Option.some l_last) {x : ℝ}
    (hx : schottkyLetterRadius l_last < |x - schottkyLetterCenter (schottkyInvLetter l_last)|) :
    (evalSL L 1 0 * x + evalSL L 1 1 ≠ 0) ∧
      ((evalSL L : PSL(2, ℝ)) • (x : OnePoint ℝ)) =
        ((realMobius (evalSL L) x : ℝ) : OnePoint ℝ) ∧
      realMobius (evalSL L) x ∈ schottkyPingIoo h := by
  induction L generalizing h with
  | nil => exact absurd rfl hne
  | cons l L ih =>
    cases L with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hh hlast
      simpa [evalSL] using realMobius_letter_mem_pingIoo l hx
    | cons l' L' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst l
      have hlast' : (l' :: L').getLast? = Option.some l_last := by simpa using hlast
      have hred' : FreeGroup.IsReduced (l' :: L') := isReduced_tail hred
      obtain ⟨hden', -, hmem'⟩ := ih (List.cons_ne_nil _ _) hred' rfl hlast'
      have hne_inv : l' ≠ schottkyInvLetter h := FreeGroup.ne_inv_of_isReduced_cons_cons hred
      have hx' : schottkyLetterRadius h <
          |realMobius (evalSL (l' :: L')) x - schottkyLetterCenter (schottkyInvLetter h)| := by
        rw [← schottkyLetterRadius_inv h]
        exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_inv.symm (Set.Ioo_subset_Icc_self hmem')
      obtain ⟨hden_h, -, hmem_h⟩ := realMobius_letter_mem_pingIoo h hx'
      have heval : evalSL (h :: l' :: L') = schottkyLetterSL h * evalSL (l' :: L') := by
        simp [evalSL]
      obtain ⟨hden_all, hmob_all⟩ := realMobius_mul hden' hden_h
      rw [← heval] at hden_all hmob_all
      refine ⟨hden_all, mk_smul_coe_eq_div hden_all, ?_⟩
      rwa [hmob_all]

private theorem invRev_head_last :
    ∀ {R : List (ℕ × Bool)} {h l : ℕ × Bool},
      R.head? = Option.some h → R.getLast? = Option.some l →
      FreeGroup.invRev R ≠ [] ∧
        (FreeGroup.invRev R).head? = Option.some (schottkyInvLetter l) ∧
        (FreeGroup.invRev R).getLast? = Option.some (schottkyInvLetter h)
  | [], _, _, hh, _ => by simp at hh
  | [a], h, l, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh hl
    simp [FreeGroup.invRev, schottkyInvLetter_def]
  | a :: b :: R, h, l, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hl' : (b :: R).getLast? = Option.some l := by simpa using hl
    obtain ⟨hne, hhd, -⟩ := invRev_head_last rfl hl'
    have hsingle : FreeGroup.invRev [a] = [schottkyInvLetter a] := by
      simp [FreeGroup.invRev, schottkyInvLetter_def]
    rw [FreeGroup.invRev_cons, hsingle]
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hne]
      exact hhd
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl

private theorem two_lt_abs_trace_evalSL_of_isCyclicallyReduced {R : List (ℕ × Bool)}
    (hne : R ≠ []) (hcyc : FreeGroup.IsCyclicallyReduced R) :
    2 < |(evalSL R : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  have hred : FreeGroup.IsReduced R := hcyc.isReduced
  obtain ⟨l₁, hl₁⟩ : ∃ l₁, R.head? = Option.some l₁ := by
    cases R with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨lk, hlk⟩ : ∃ lk, R.getLast? = Option.some lk := by
    refine ⟨R.getLast hne, ?_⟩
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hne_cyc : l₁ ≠ schottkyInvLetter lk := by
    intro heq
    have hc := (FreeGroup.isCyclicallyReduced_iff.mp hcyc).2 lk hlk l₁ hl₁
    rw [heq, schottkyInvLetter_def] at hc
    cases hk2 : lk.2 <;> simp [hk2] at hc
  let M : SL(2, ℝ) := evalSL R
  have hmaps : MapsTo (realMobius M) (schottkyPingIcc l₁) (schottkyPingIcc l₁) := by
    intro x hx
    have hsep : schottkyLetterRadius lk < |x - schottkyLetterCenter (schottkyInvLetter lk)| := by
      rw [← schottkyLetterRadius_inv lk]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_cyc.symm hx
    exact Set.Ioo_subset_Icc_self (evalSL_real_maps hne hred hl₁ hlk hsep).2.2
  have hcont : ContinuousOn (realMobius M) (schottkyPingIcc l₁) := by
    intro x hx
    have hsep : schottkyLetterRadius lk < |x - schottkyLetterCenter (schottkyInvLetter lk)| := by
      rw [← schottkyLetterRadius_inv lk]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_cyc.symm hx
    have hden := (evalSL_real_maps hne hred hl₁ hlk hsep).1
    exact (((continuous_const.mul continuous_id |>.add continuous_const).continuousAt).div
      ((continuous_const.mul continuous_id |>.add continuous_const).continuousAt)
      hden).continuousWithinAt
  have hle_dom : schottkyLetterCenter l₁ - schottkyLetterRadius l₁ ≤
      schottkyLetterCenter l₁ + schottkyLetterRadius l₁ := by
    linarith [schottkyLetterRadius_pos l₁]
  obtain ⟨x₁, hx₁_mem, hx₁_fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hcont hle_dom hmaps
  have hx₁_oo : x₁ ∈ schottkyPingIoo l₁ := by
    have hsep : schottkyLetterRadius lk <
        |x₁ - schottkyLetterCenter (schottkyInvLetter lk)| := by
      rw [← schottkyLetterRadius_inv lk]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_cyc.symm hx₁_mem
    have hmem := (evalSL_real_maps hne hred hl₁ hlk hsep).2.2
    rwa [show realMobius M x₁ = x₁ from hx₁_fix] at hmem
  have hinv_red : FreeGroup.IsReduced (FreeGroup.invRev R) := FreeGroup.isReduced_invRev.mpr hred
  obtain ⟨hinv_ne, hinv_head, hinv_last⟩ := invRev_head_last hl₁ hlk
  have hne_inv_cyc : schottkyInvLetter lk ≠ schottkyInvLetter (schottkyInvLetter l₁) := by
    rw [schottkyInvLetter_inv]
    exact hne_cyc.symm
  have hmaps_inv : MapsTo (realMobius M⁻¹) (schottkyPingIcc (schottkyInvLetter lk))
      (schottkyPingIcc (schottkyInvLetter lk)) := by
    intro x hx
    have hsep : schottkyLetterRadius (schottkyInvLetter l₁) <
        |x - schottkyLetterCenter (schottkyInvLetter (schottkyInvLetter l₁))| := by
      rw [← schottkyLetterRadius_inv (schottkyInvLetter l₁)]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_inv_cyc.symm hx
    have hmem := (evalSL_real_maps hinv_ne hinv_red hinv_head hinv_last hsep).2.2
    rw [evalSL_invRev] at hmem
    exact Set.Ioo_subset_Icc_self hmem
  have hcont_inv : ContinuousOn (realMobius M⁻¹) (schottkyPingIcc (schottkyInvLetter lk)) := by
    intro x hx
    have hsep : schottkyLetterRadius (schottkyInvLetter l₁) <
        |x - schottkyLetterCenter (schottkyInvLetter (schottkyInvLetter l₁))| := by
      rw [← schottkyLetterRadius_inv (schottkyInvLetter l₁)]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_inv_cyc.symm hx
    have hden := (evalSL_real_maps hinv_ne hinv_red hinv_head hinv_last hsep).1
    rw [evalSL_invRev] at hden
    exact (((continuous_const.mul continuous_id |>.add continuous_const).continuousAt).div
      ((continuous_const.mul continuous_id |>.add continuous_const).continuousAt)
      hden).continuousWithinAt
  have hle_dom2 : schottkyLetterCenter (schottkyInvLetter lk) -
        schottkyLetterRadius (schottkyInvLetter lk) ≤
      schottkyLetterCenter (schottkyInvLetter lk) +
        schottkyLetterRadius (schottkyInvLetter lk) := by
    linarith [schottkyLetterRadius_pos (schottkyInvLetter lk)]
  obtain ⟨x₂, hx₂_mem, hx₂_fix⟩ :=
    exists_mem_Icc_isFixedPt_of_mapsTo hcont_inv hle_dom2 hmaps_inv
  have hx₂_oo : x₂ ∈ schottkyPingIoo (schottkyInvLetter lk) := by
    have hsep : schottkyLetterRadius (schottkyInvLetter l₁) <
        |x₂ - schottkyLetterCenter (schottkyInvLetter (schottkyInvLetter l₁))| := by
      rw [← schottkyLetterRadius_inv (schottkyInvLetter l₁)]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_inv_cyc.symm hx₂_mem
    have hmem := (evalSL_real_maps hinv_ne hinv_red hinv_head hinv_last hsep).2.2
    rw [evalSL_invRev] at hmem
    rwa [show realMobius M⁻¹ x₂ = x₂ from hx₂_fix] at hmem
  have hx₂_psl : (M : PSL(2, ℝ)) • (x₂ : OnePoint ℝ) = (x₂ : OnePoint ℝ) := by
    have hsep : schottkyLetterRadius (schottkyInvLetter l₁) <
        |x₂ - schottkyLetterCenter (schottkyInvLetter (schottkyInvLetter l₁))| := by
      rw [← schottkyLetterRadius_inv (schottkyInvLetter l₁)]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_inv_cyc.symm hx₂_mem
    have hact_inv := (evalSL_real_maps hinv_ne hinv_red hinv_head hinv_last hsep).2.1
    rw [evalSL_invRev, show realMobius M⁻¹ x₂ = x₂ from hx₂_fix] at hact_inv
    have hact_inv' : ((M : PSL(2, ℝ))⁻¹ • (x₂ : OnePoint ℝ)) = (x₂ : OnePoint ℝ) := by
      simpa using hact_inv
    calc (M : PSL(2, ℝ)) • (x₂ : OnePoint ℝ)
        = (M : PSL(2, ℝ)) • ((M : PSL(2, ℝ))⁻¹ • (x₂ : OnePoint ℝ)) := by rw [hact_inv']
      _ = (x₂ : OnePoint ℝ) := smul_inv_smul _ _
  have hden₁ : M 1 0 * x₁ + M 1 1 ≠ 0 := by
    have hsep : schottkyLetterRadius lk <
        |x₁ - schottkyLetterCenter (schottkyInvLetter lk)| := by
      rw [← schottkyLetterRadius_inv lk]
      exact schottkyRadius_lt_abs_sub_of_mem_pingIcc hne_cyc.symm hx₁_mem
    exact (evalSL_real_maps hne hred hl₁ hlk hsep).1
  have hden₂ : M 1 0 * x₂ + M 1 1 ≠ 0 := by
    intro h0
    have hsm : (M : PSL(2, ℝ)) • (x₂ : OnePoint ℝ) = ∞ := by
      simp [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, h0]
    exact OnePoint.coe_ne_infty x₂ (hx₂_psl.symm.trans hsm)
  have hx₂_eq : realMobius M x₂ = x₂ := by
    have h1 := mk_smul_coe_eq_div hden₂
    rw [hx₂_psl] at h1
    exact OnePoint.coe_injective h1.symm
  have hx_ne : x₁ ≠ x₂ := by
    intro heq
    subst heq
    have hsep := schottkySeparation_of_ne hne_cyc
    have h1 : |schottkyLetterCenter l₁ - x₁| < schottkyLetterRadius l₁ := by
      rw [abs_sub_comm]
      exact abs_lt.mpr (by rcases hx₁_oo with ⟨ha, hb⟩; constructor <;> linarith)
    have h2 : |x₁ - schottkyLetterCenter (schottkyInvLetter lk)| <
        schottkyLetterRadius (schottkyInvLetter lk) := abs_lt.mpr (by
      rcases hx₂_oo with ⟨ha, hb⟩; constructor <;> linarith)
    have htri : |schottkyLetterCenter l₁ - schottkyLetterCenter (schottkyInvLetter lk)| ≤
        |schottkyLetterCenter l₁ - x₁| +
          |x₁ - schottkyLetterCenter (schottkyInvLetter lk)| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (schottkyLetterCenter l₁ - x₁) (x₁ - schottkyLetterCenter (schottkyInvLetter lk))
    linarith
  have hq₁ : M 1 0 * x₁ ^ 2 + (M 1 1 - M 0 0) * x₁ - M 0 1 = 0 := by
    have := (div_eq_iff hden₁).mp hx₁_fix
    linear_combination -this
  have hq₂ : M 1 0 * x₂ ^ 2 + (M 1 1 - M 0 0) * x₂ - M 0 1 = 0 := by
    have := (div_eq_iff hden₂).mp hx₂_eq
    linear_combination -this
  have hc_ne : M 1 0 ≠ 0 := by
    intro hc0
    have hsub : (M 1 1 - M 0 0) * (x₁ - x₂) = 0 := by
      linear_combination hq₁ - hq₂ + hc0 * (x₂ ^ 2 - x₁ ^ 2)
    have hda : M 1 1 = M 0 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hx_ne))
    have hb0 : M 0 1 = 0 := by linear_combination -hq₁ + hc0 * x₁ ^ 2 + hda * x₁
    have hdet := M.fin_two_mul_sub_mul_eq_one
    rw [hc0, hb0, mul_zero, sub_zero, hda] at hdet
    have hpsl1 : (M : PSL(2, ℝ)) = 1 := by
      have ha1 : M 0 0 = 1 ∨ M 0 0 = -1 := sq_eq_one_iff.mp (by linear_combination hdet)
      rcases ha1 with ha | ha
      · have hM1 : M = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hda, hb0, hc0]
        rw [hM1, QuotientGroup.mk_one]
      · have hM1 : M = -1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hda, hb0, hc0]
        rw [← QuotientGroup.mk_one]
        apply mk_eq_mk_iff.mpr
        right
        rw [hM1, neg_neg]
    have hz : ∀ l : ℕ × Bool, schottkyLetterRadius l <
        ‖(UpperHalfPlane.I : ℂ) - (schottkyLetterCenter (schottkyInvLetter l) : ℂ)‖ := by
      intro l
      have hI : (UpperHalfPlane.I : ℂ) = (geodesicLine 1 0 : ℂ) := by
        apply Complex.ext <;> simp [geodesicLine_one_apply]
      rw [hI]
      exact schottkyRadius_lt_norm_geodesicLine_one l 0
    obtain ⟨w, -, hdisk, -⟩ := schottkyEvalWord_mem_pingDisk_and_im_lt hne hred hz
    have hgt := abs_re_gt_two_mul_radius_of_mem_pingDisk hdisk
    have h4 := schottkyLetterRadius_ge_four w
    rw [← evalSL_mk, show (M : PSL(2, ℝ)) = 1 from hpsl1, one_smul] at hgt
    norm_num at hgt
    linarith
  have hsum : M 1 0 * (x₁ + x₂) = M 0 0 - M 1 1 := by
    have hsub : M 1 0 * (x₁ - x₂) * (x₁ + x₂) = (M 0 0 - M 1 1) * (x₁ - x₂) := by
      linear_combination hq₁ - hq₂
    exact mul_right_cancel₀ (sub_ne_zero.mpr hx_ne) (by linear_combination hsub)
  have hprod : M 1 0 * (x₁ * x₂) = -M 0 1 := by
    linear_combination x₁ * hsum - hq₁
  have hdet := M.fin_two_mul_sub_mul_eq_one
  have htr_sq : (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 =
      (M 1 0 * (x₁ - x₂)) ^ 2 := by
    simp only [Matrix.trace_fin_two]
    linear_combination -(M 0 0 - M 1 1 + M 1 0 * (x₁ + x₂)) * hsum + 4 * hdet + 4 * M 1 0 * hprod
  have hpos : 0 < (M 1 0 * (x₁ - x₂)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hc_ne (sub_ne_zero.mpr hx_ne))
  nlinarith [abs_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ).trace,
    sq_abs (M : Matrix (Fin 2) (Fin 2) ℝ).trace]

private theorem trace_conj_inv_eq {G₀ M : SL(2, ℝ)} :
    ((G₀ * M * G₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have hmul : (G₀⁻¹ : SL(2, ℝ)) * G₀ = 1 := inv_mul_cancel G₀
  have hmul' : ((G₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (G₀ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hmul, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul', Matrix.one_mul]

/-- Every nontrivial element of `schottkyGroup` lifts to a strictly hyperbolic matrix
(`2 < |A.trace|` and `A.IsHyperbolic`). -/
theorem hyperbolic_trace_schottkyGroup {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ schottkyGroup)
    (hne : (A : PSL(2, ℝ)) ≠ 1) :
    2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  obtain ⟨x, hx⟩ := mem_schottkyGroup_iff.mp hA
  have hx1 : x ≠ 1 := by
    rintro rfl
    exact hne (by simpa using hx.symm)
  let C := FreeGroup.reduceCyclically.conjugator (FreeGroup.toWord x)
  let R := FreeGroup.reduceCyclically (FreeGroup.toWord x)
  have hR_ne : R ≠ [] := mt FreeGroup.reduceCyclically_toWord_eq_nil_iff.mp hx1
  have hR_cyc : FreeGroup.IsCyclicallyReduced R :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hdecomp : C ++ R ++ FreeGroup.invRev C = FreeGroup.toWord x :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically (FreeGroup.toWord x)
  let G₀ : SL(2, ℝ) := evalSL C
  let M : SL(2, ℝ) := evalSL R
  have hpsl : (A : PSL(2, ℝ)) = ((G₀ * M * G₀⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← hx, schottkyHom_eq_evalWord, ← hdecomp, schottkyEvalWord_append, schottkyEvalWord_append,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, evalSL_mk, evalSL_mk,
      ← evalSL_mk (FreeGroup.invRev C), evalSL_invRev]
  have hcases := mk_eq_mk_iff.mp hpsl.symm
  have htr_M : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
    two_lt_abs_trace_evalSL_of_isCyclicallyReduced hR_ne hR_cyc
  have htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rcases hcases with rfl | rfl
    · rw [trace_conj_inv_eq]
      exact htr_M
    · have hneg :
          (((-(G₀ * M * G₀⁻¹) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).trace =
            -((G₀ * M * G₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
        simp
      rw [hneg, abs_neg, trace_conj_inv_eq]
      exact htr_M
  exact ⟨htr, (Matrix.isHyperbolic_iff_two_lt_abs_trace A.det_coe).mpr htr⟩

/-- `schottkyGroup` contains no parabolic elements. -/
theorem no_parabolic_schottkyGroup (γ : schottkyGroup) : ¬IsParabolic (γ : PSL(2, ℝ)) := by
  intro hpar
  have hne : (γ : PSL(2, ℝ)) ≠ 1 := hpar.ne_one
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  have hhyp := (hyperbolic_trace_schottkyGroup (hA ▸ γ.2) (hA ▸ hne)).2
  rw [← hA, isParabolic_mk_iff] at hpar
  have hdiscr : (A : Matrix (Fin 2) (Fin 2) ℝ).discr = 0 := hpar.2
  have hpos : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).discr := hhyp
  linarith

/-- `schottkyGroup` contains no elliptic elements. -/
theorem no_elliptic_schottkyGroup {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ schottkyGroup)
    (hne : (A : PSL(2, ℝ)) ≠ 1) :
    ¬Matrix.GeneralLinearGroup.IsElliptic (Matrix.SpecialLinearGroup.mapGL ℝ A) := by
  intro hell
  have htr := (hyperbolic_trace_schottkyGroup hA hne).1
  have hlt := (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).mp hell
  linarith

/-- `schottkyGroup` acts freely on the upper half-plane `ℍ`. -/
theorem free_action_schottkyGroup (γ : schottkyGroup) (z : ℍ)
    (hz : (γ : PSL(2, ℝ)) • z = z) : γ = 1 := by
  by_contra h1
  have hne : (γ : PSL(2, ℝ)) ≠ 1 := fun h ↦ h1 (Subtype.ext h)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  have hAz : A • z = z := by
    rwa [← UpperHalfPlane.pslMk_smul, hA]
  exact no_elliptic_schottkyGroup (hA ▸ γ.2) (hA ▸ hne)
    (Matrix.SpecialLinearGroup.isElliptic_of_smul_eq_self_of_ne_one hAz (hA ▸ hne))

/-- `schottkyGroup` is torsion-free (`orderOf γ = 0` for all `γ ≠ 1`). -/
theorem torsionFree_schottkyGroup (γ : schottkyGroup) (hne : γ ≠ 1) : orderOf γ = 0 := by
  by_contra h0
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  have hAne : (A : PSL(2, ℝ)) ≠ 1 := fun h ↦ hne (Subtype.ext (hA.symm.trans h))
  have htr := (hyperbolic_trace_schottkyGroup (hA ▸ γ.2) hAne).1
  have hpow_tr := Matrix.two_lt_abs_trace_pow A.det_coe htr h0
  rw [← Matrix.SpecialLinearGroup.coe_pow] at hpow_tr
  have hpow1 : ((1 : SL(2, ℝ)) : PSL(2, ℝ)) = ((A ^ orderOf γ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [QuotientGroup.mk_one, QuotientGroup.mk_pow, hA, ← Subgroup.coe_pow,
      pow_orderOf_eq_one, Subgroup.coe_one]
  have hcases := mk_eq_mk_iff.mp hpow1
  rcases hcases with h1 | h1
  · have htr2 : ((A ^ orderOf γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
      rw [h1]
      simp
    rw [htr2] at hpow_tr
    norm_num at hpow_tr
  · have htr2 : ((A ^ orderOf γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 := by
      rw [h1]
      simp
    rw [htr2] at hpow_tr
    norm_num at hpow_tr

end Papers.arxiv_2512_13519
