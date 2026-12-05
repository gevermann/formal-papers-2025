module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.ABP
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17020.AcyclicBuilder

/-!
# Inductive Translation from Algebraic Branching Programs to Simple Acyclic pMCs

This module formalizes Lemma 2 (`lem:ind-constr`, `main.tex:480–564`) of `arXiv:2504.17020`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `lem_ind_constr`: **Lemma 2 (`lem:ind-constr`, `main.tex:480–482`)** — given any ABP `A : ABP m`
  of width `w = A.width` and edge support bound `s = A.maxEdgeSupport`, constructs `N > 0`,
  `β : ℚ`, and a simple well-formed acyclic pMC `M : ParametricMC m n` such that:
  - `A.eval = C β + C (N : ℚ) * M.valueNum 0` and `M.valueDen = 1` (hence
    `evalReal A.eval v = β + N * M.valueFunction 0 v` for every `v`),
  - `n ≤ (4 * s * w + 2) * A.size + m + 2`,
  - `bitLen N`, `bitLen β.num.natAbs`, `bitLen β.den`, and `polyRepSize (M.P i j)` are all
    polynomially bounded in `A.size`, `w`, `s`, and `A.maxEdgeRepSize`.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix

/-! ### Helper: Variable-Gadget Accumulation for One Edge of an ABP Layer -/

private def PreservesAcyclic {m : ℕ} (G_prev G : AcyclicPMC m)
    (φ : Fin (G_prev.numAux + 2) → Fin (G.numAux + 2)) : Prop :=
  (∀ x, G.valPoly (φ x) = G_prev.valPoly x) ∧
  (∀ x, x ≠ ⟨G_prev.numAux, by omega⟩ → φ x ≠ ⟨G.numAux, by omega⟩) ∧
  (∀ x, x ≠ ⟨G_prev.numAux + 1, by omega⟩ → φ x ≠ ⟨G.numAux + 1, by omega⟩)

private theorem abp_build_ks {m : ℕ} (G_prev G₁ : AcyclicPMC m)
    (φ₁ : Fin (G_prev.numAux + 2) → Fin (G₁.numAux + 2))
    (E D_r K_t B_bound : ℕ) (B_v : ℤ)
    (vPos vNeg : Fin (G_prev.numAux + 2))
    (pEdge : MvPolynomial (Fin m) ℚ) (cInt : (Fin m →₀ ℕ) → ℤ)
    (hPres₁ : PreservesAcyclic G_prev G₁ φ₁)
    (hGB₁ : G₁.entryBound ≤ B_bound) (hG6₁ : 6 ≤ G₁.entryBound)
    (hvB : B_v.natAbs ≤ D_r)
    (hvPos_ne : vPos ≠ ⟨G_prev.numAux, by omega⟩)
    (hvNeg_ne : vNeg ≠ ⟨G_prev.numAux + 1, by omega⟩)
    (hvDual : G_prev.valPoly vNeg = 1 - G_prev.valPoly vPos)
    (hE_pos : 1 ≤ E) (hD_pos : 1 ≤ D_r) (hKt_pos : 1 ≤ K_t)
    (hcInt_eq : ∀ α, (E : ℚ) * pEdge.coeff α = (cInt α : ℚ))
    (ks : List (Fin m)) :
    let D_next := K_t * E * D_r
    ∃ (G₂ : AcyclicPMC m) (φ₂ : Fin (G_prev.numAux + 2) → Fin (G₂.numAux + 2))
      (ψ₂ : Fin (G₁.numAux + 2) → Fin (G₂.numAux + 2))
      (pK dK : List (ℕ × Fin (G₂.numAux + 2)))
      (cK : ℤ),
      PreservesAcyclic G_prev G₂ φ₂ ∧ G₂.entryBound ≤ B_bound ∧ 6 ≤ G₂.entryBound ∧
      (∀ y, G₂.valPoly (ψ₂ y) = G₁.valPoly y ∧
        (y ≠ ⟨G₁.numAux, by omega⟩ → ψ₂ y ≠ ⟨G₂.numAux, by omega⟩) ∧
        (y ≠ ⟨G₁.numAux + 1, by omega⟩ → ψ₂ y ≠ ⟨G₂.numAux + 1, by omega⟩)) ∧
      G₂.numAux ≤ G₁.numAux + 4 * ks.length ∧
      (pK.map Prod.fst).sum = (dK.map Prod.fst).sum ∧
      (pK.map Prod.fst).sum ≤ 3 * D_r *
        (ks.map fun k => (cInt (Finsupp.single k 1)).natAbs).sum ∧
      cK.natAbs ≤ 2 * D_r *
        (ks.map fun k => (cInt (Finsupp.single k 1)).natAbs).sum ∧
      (dK.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum =
        C (((pK.map Prod.fst).sum : ℚ) / (D_next : ℚ)) -
        (pK.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum ∧
      (ks.map fun k => C (pEdge.coeff (Finsupp.single k 1)) * X k *
        (C ((B_v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos)).sum =
        C ((cK : ℚ) / ((E * D_r : ℕ) : ℚ)) +
        C (K_t : ℚ) *
          (pK.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum := by
  intro D_next
  have hEne : (E : ℚ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
  have hDne : (D_r : ℚ) ≠ 0 := by exact_mod_cast (show D_r ≠ 0 by omega)
  have hKne : (K_t : ℚ) ≠ 0 := by exact_mod_cast (show K_t ≠ 0 by omega)
  induction ks with
  | nil =>
    exact ⟨G₁, φ₁, id, [], [], 0, hPres₁, hGB₁, hG6₁, fun y => ⟨rfl, id, id⟩,
      by simp, rfl, by simp, by simp, by simp, by simp⟩
  | cons k ks' ihk =>
    obtain ⟨G₂, φ₂, ψ₂, pK, dK, cK, hPres₂, hGB₂, hG6₂, hψ₂, hnum₂, hsum_eq₂, hsum_le₂,
      hcK_le₂, hdual₂, heval₂⟩ := ihk
    let aInt : ℤ := cInt (Finsupp.single k 1)
    let abInt : ℤ := aInt * B_v
    let flip1 : Bool := decide (abInt < 0)
    let w1 : ℕ := abInt.natAbs
    let sh1 : ℤ := if abInt < 0 then abInt else 0
    let flip2 : Bool := decide (aInt < 0)
    let w2 : ℕ := aInt.natAbs * D_r
    let w2b : ℕ := if aInt < 0 then aInt.natAbs * D_r else 0
    let sh2 : ℤ := if aInt < 0 then aInt * (D_r : ℤ) else 0
    let t2 : Fin (G₂.numAux + 2) := ⟨G₂.numAux + 1, by omega⟩
    have ht2_ne : t2 ≠ ⟨G₂.numAux, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp [t2] at this
    let H1 := G₂.addVarGadget k flip1 t2 ht2_ne hG6₂
    let sH1 : Fin (H1.numAux + 2) := ⟨H1.numAux, by omega⟩
    have hsH1_ne : sH1 ≠ ⟨H1.numAux + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp [sH1] at this
    let H2 := H1.addDualVarGadget k flip1 sH1 hsH1_ne hG6₂
    let posH2 : Fin (H2.numAux + 2) := (φ₂ vPos).succ.succ
    have hH2_n : H2.numAux = G₂.numAux + 2 := rfl
    have hposH2_ne : posH2 ≠ ⟨H2.numAux, by omega⟩ := by
      have h1 := hPres₂.2.1 vPos hvPos_ne
      intro h; apply h1; ext; have := congrArg Fin.val h
      simp [posH2, hH2_n] at this; omega
    let H3 := H2.addVarGadget k flip2 posH2 hposH2_ne hG6₂
    let negH3 : Fin (H3.numAux + 2) := (φ₂ vNeg).succ.succ.succ
    have hH3_n : H3.numAux = G₂.numAux + 3 := rfl
    have hnegH3_ne : negH3 ≠ ⟨H3.numAux + 1, by omega⟩ := by
      have h1 := hPres₂.2.2 vNeg hvNeg_ne
      intro h; apply h1; ext; have := congrArg Fin.val h
      simp [negH3, hH3_n] at this; omega
    let H4 := H3.addDualVarGadget k flip2 negH3 hnegH3_ne hG6₂
    have hH4_n : H4.numAux = G₂.numAux + 4 := rfl
    let lift4 (y : Fin (G₂.numAux + 2)) : Fin (H4.numAux + 2) := y.succ.succ.succ.succ
    have hPres4 : PreservesAcyclic G_prev H4 (fun x => lift4 (φ₂ x)) := by
      refine ⟨fun x => hPres₂.1 x, fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := hPres₂.2.1 x hx
        intro h; apply h1; ext; have := congrArg Fin.val h
        simp [lift4, hH4_n] at this; omega
      · have h1 := hPres₂.2.2 x hx
        intro h; apply h1; ext; have := congrArg Fin.val h
        simp [lift4, hH4_n] at this; omega
    let g1P : Fin (H4.numAux + 2) := (0 : Fin (H1.numAux + 2)).succ.succ.succ
    let g1D : Fin (H4.numAux + 2) := (0 : Fin (H2.numAux + 2)).succ.succ
    let g2P : Fin (H4.numAux + 2) := (0 : Fin (H3.numAux + 2)).succ
    let g2D : Fin (H4.numAux + 2) := 0
    have hg1P : H4.valPoly g1P = if flip1 then 1 - X k else X k := by
      change H1.valPoly 0 = _
      rw [G₂.addVarGadget_valPoly_zero, G₂.hval_target, mul_one]
    have hg1D : H4.valPoly g1D = 1 - (if flip1 then 1 - X k else X k) := by
      change H2.valPoly 0 = _
      have hs0 : H1.valPoly sH1 = 1 - (1 : MvPolynomial (Fin m) ℚ) := by
        rw [H1.hval_sink, sub_self]
      simpa using H1.addDualVarGadget_valPoly_zero k flip1 sH1 hsH1_ne hG6₂ hs0
    have hg2P : H4.valPoly g2P =
        (if flip2 then 1 - X k else X k) * G_prev.valPoly vPos := by
      have hH2_6 : 6 ≤ H2.entryBound := hG6₂
      exact (H2.addVarGadget_valPoly_zero k flip2 posH2 hposH2_ne hH2_6).trans
        (congrArg _ (hPres₂.1 vPos))
    have hg2D : H4.valPoly g2D =
        1 - (if flip2 then 1 - X k else X k) * G_prev.valPoly vPos := by
      have hvn : H3.valPoly negH3 = 1 - G_prev.valPoly vPos := by
        change G₂.valPoly (φ₂ vNeg) = _
        rw [hPres₂.1 vNeg, hvDual]
      exact H3.addDualVarGadget_valPoly_zero k flip2 negH3 hnegH3_ne hG6₂ hvn
    let pNew : List (ℕ × Fin (H4.numAux + 2)) :=
      (w1, g1P) :: (w2, g2P) :: (w2b, lift4 (φ₂ vNeg)) :: pK.map fun p => (p.1, lift4 p.2)
    let dNew : List (ℕ × Fin (H4.numAux + 2)) :=
      (w1, g1D) :: (w2, g2D) :: (w2b, lift4 (φ₂ vPos)) :: dK.map fun p => (p.1, lift4 p.2)
    have hlift_val : ∀ y, H4.valPoly (lift4 y) = G₂.valPoly y := fun _ => rfl
    have hw1_le : w1 ≤ aInt.natAbs * D_r := by
      dsimp only [w1, abInt]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hvB
    have hsh1_le : sh1.natAbs ≤ aInt.natAbs * D_r := by
      dsimp only [sh1]; split_ifs
      · exact hw1_le
      · exact Nat.zero_le _
    have hsh2_le : sh2.natAbs ≤ aInt.natAbs * D_r := by
      dsimp only [sh2]; split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast]
      · exact Nat.zero_le _
    have hDnext_eq : (D_next : ℚ) = (K_t : ℚ) * ((E * D_r : ℕ) : ℚ) := by
      dsimp only [D_next]; push_cast; ring
    have hKt_div : ∀ z : ℕ, C (σ := Fin m) (K_t : ℚ) * C ((z : ℚ) / (D_next : ℚ)) =
        C ((z : ℚ) / ((E * D_r : ℕ) : ℚ)) := fun z => by
      rw [← map_mul]; congr 1; rw [hDnext_eq]; field_simp [hKne, hEne, hDne]
    refine ⟨H4, fun x => lift4 (φ₂ x), fun y => lift4 (ψ₂ y), pNew, dNew, sh1 + sh2 + cK,
      hPres4, hGB₂, hG6₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      refine ⟨(hψ₂ y).1, fun hy h => (hψ₂ y).2.1 hy (Fin.ext (by
          have := congrArg Fin.val h; simp [lift4, hH4_n] at this; omega)),
        fun hy h => (hψ₂ y).2.2 hy (Fin.ext (by
          have := congrArg Fin.val h; simp [lift4, hH4_n] at this; omega))⟩
    · change G₂.numAux + 4 ≤ G₁.numAux + 4 * (ks'.length + 1); omega
    · simp only [pNew, dNew, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, hsum_eq₂]
    · have hmap_pK : ((pK.map fun p => (p.1, lift4 p.2)).map Prod.fst).sum =
          (pK.map Prod.fst).sum := by simp [List.map_map, Function.comp_def]
      simp only [pNew, List.map_cons, List.sum_cons, hmap_pK, mul_add]
      have hw2b_le : w2b ≤ aInt.natAbs * D_r := by dsimp only [w2b]; split_ifs <;> omega
      have h3a : w1 + (w2 + w2b) ≤ 3 * D_r * aInt.natAbs := by
        have hmul : 3 * D_r * aInt.natAbs = 3 * (aInt.natAbs * D_r) := by ring
        dsimp only [w2]; omega
      dsimp only [aInt] at h3a
      omega
    · simp only [List.map_cons, List.sum_cons, mul_add]
      have h1 : (sh1 + sh2 + cK).natAbs ≤ sh1.natAbs + sh2.natAbs + cK.natAbs :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
      have hmul : 2 * D_r * aInt.natAbs = 2 * (aInt.natAbs * D_r) := by ring
      dsimp only [aInt] at hmul hsh1_le hsh2_le
      omega
    · simp only [dNew, pNew, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, hdual₂, hg1D, hg1P, hg2D, hg2P, hlift_val, hPres₂.1, hvDual]
      simp only [Nat.cast_add, add_div, map_add]
      ring
    · simp only [pNew, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        hg1P, hg2P, hlift_val, hPres₂.1, hvDual]
      rw [heval₂]
      have hcoeff_k : pEdge.coeff (Finsupp.single k 1) = (aInt : ℚ) / (E : ℚ) := by
        have h := hcInt_eq (Finsupp.single k 1)
        dsimp only [aInt]; field_simp [hEne]; linarith
      rw [hcoeff_k]
      simp only [Int.cast_add, add_div, map_add, mul_add, ← mul_assoc, hKt_div]
      have hterm1 : C ((abInt : ℚ) / ((E * D_r : ℕ) : ℚ)) * X k =
          C ((sh1 : ℚ) / ((E * D_r : ℕ) : ℚ)) +
          C ((w1 : ℚ) / ((E * D_r : ℕ) : ℚ)) * (if flip1 then 1 - X k else X k) := by
        by_cases hneg : abInt < 0
        · have hw1_q : (w1 : ℚ) = -(abInt : ℚ) := by
            have : (w1 : ℤ) = -abInt := by dsimp only [w1]; omega
            exact_mod_cast this
          simp only [flip1, hneg, decide_true, ite_true, sh1, hw1_q, neg_div,
            map_neg, mul_sub, mul_one]
          ring
        · have hw1_q : (w1 : ℚ) = (abInt : ℚ) := by
            have : (w1 : ℤ) = abInt := by dsimp only [w1]; omega
            exact_mod_cast this
          simp only [flip1, hneg, decide_false, Bool.false_eq_true, ite_false, sh1, Int.cast_zero,
            zero_div, map_zero, zero_add, hw1_q]
      have hterm2 : C (((aInt : ℚ) * (D_r : ℚ)) / ((E * D_r : ℕ) : ℚ)) *
            (X k * G_prev.valPoly vPos) =
          C ((sh2 : ℚ) / ((E * D_r : ℕ) : ℚ)) +
          C ((w2 : ℚ) / ((E * D_r : ℕ) : ℚ)) *
            ((if flip2 then 1 - X k else X k) * G_prev.valPoly vPos) +
          C ((w2b : ℚ) / ((E * D_r : ℕ) : ℚ)) * (1 - G_prev.valPoly vPos) := by
        by_cases hneg : aInt < 0
        · have hw2_q : (w2 : ℚ) = -(aInt : ℚ) * (D_r : ℚ) := by
            have ha : (aInt.natAbs : ℤ) = -aInt := by omega
            have : (w2 : ℤ) = (-aInt) * (D_r : ℤ) := by dsimp only [w2]; rw [Nat.cast_mul, ha]
            exact_mod_cast this
          have hw2b_q : (w2b : ℚ) = -(aInt : ℚ) * (D_r : ℚ) := by
            simp only [w2b, hneg, ite_true]; exact hw2_q
          simp only [flip2, hneg, decide_true, ite_true, sh2, Int.cast_mul,
            Int.cast_natCast, hw2_q, hw2b_q, neg_mul, neg_div, map_neg]
          ring
        · have hw2_q : (w2 : ℚ) = (aInt : ℚ) * (D_r : ℚ) := by
            have ha : (aInt.natAbs : ℤ) = aInt := by omega
            have : (w2 : ℤ) = aInt * (D_r : ℤ) := by dsimp only [w2]; rw [Nat.cast_mul, ha]
            exact_mod_cast this
          simp only [flip2, hneg, decide_false, Bool.false_eq_true, ite_false, sh2, w2b,
            Int.cast_zero, Nat.cast_zero, zero_div, map_zero, zero_add, zero_mul, add_zero, hw2_q]
      have hprod_split :
          C ((aInt : ℚ) / (E : ℚ)) * X k * C ((B_v : ℚ) / (D_r : ℚ)) +
            C ((aInt : ℚ) / (E : ℚ)) * X k * G_prev.valPoly vPos =
          C ((abInt : ℚ) / ((E * D_r : ℕ) : ℚ)) * X k +
          C (((aInt : ℚ) * (D_r : ℚ)) / ((E * D_r : ℕ) : ℚ)) *
            (X k * G_prev.valPoly vPos) := by
        have h1 : C (σ := Fin m) ((aInt : ℚ) / (E : ℚ)) * C ((B_v : ℚ) / (D_r : ℚ)) =
            C ((abInt : ℚ) / ((E * D_r : ℕ) : ℚ)) := by
          rw [← map_mul]; congr 1; dsimp only [abInt]; push_cast; field_simp [hEne, hDne]
        have h2 : C (σ := Fin m) ((aInt : ℚ) / (E : ℚ)) =
            C (((aInt : ℚ) * (D_r : ℚ)) / ((E * D_r : ℕ) : ℚ)) := by
          congr 1; push_cast; field_simp [hEne, hDne]
        calc C ((aInt : ℚ) / (E : ℚ)) * X k * C ((B_v : ℚ) / (D_r : ℚ)) +
              C ((aInt : ℚ) / (E : ℚ)) * X k * G_prev.valPoly vPos
            = (C ((aInt : ℚ) / (E : ℚ)) * C ((B_v : ℚ) / (D_r : ℚ))) * X k +
              C ((aInt : ℚ) / (E : ℚ)) * (X k * G_prev.valPoly vPos) := by ring
          _ = _ := by rw [h1, h2]
      rw [hprod_split, hterm1, hterm2]
      ring

private theorem abp_build_vs {m : ℕ} (A : ABP m) (t_cur : Fin A.numLayers)
    (G_prev G : AcyclicPMC m) (φ : Fin (G_prev.numAux + 2) → Fin (G.numAux + 2))
    (E D_r K_t B_bound s : ℕ) (u : Fin (A.layerWidth t_cur.castSucc))
    (cInt : Fin (A.layerWidth t_cur.succ) → (Fin m →₀ ℕ) → ℤ)
    (B_v : Fin (A.layerWidth t_cur.succ) → ℤ)
    (posV negV : Fin (A.layerWidth t_cur.succ) → Fin (G_prev.numAux + 2))
    (hPres : PreservesAcyclic G_prev G φ) (hGB : G.entryBound ≤ B_bound) (hG6 : 6 ≤ G.entryBound)
    (hE_pos : 1 ≤ E) (hD_pos : 1 ≤ D_r) (hKt_pos : 1 ≤ K_t)
    (hs : ∀ v, (A.weight t_cur u v).support.card ≤ s)
    (hVert : ∀ v, (B_v v).natAbs ≤ D_r ∧ posV v ≠ ⟨G_prev.numAux, by omega⟩ ∧
      negV v ≠ ⟨G_prev.numAux + 1, by omega⟩ ∧
      G_prev.valPoly (negV v) = 1 - G_prev.valPoly (posV v))
    (hcInt_eq : ∀ v α, (E : ℚ) * (A.weight t_cur u v).coeff α = (cInt v α : ℚ))
    (vs : List (Fin (A.layerWidth t_cur.succ))) :
    let D_next := K_t * E * D_r
    let varsOf := fun v : Fin (A.layerWidth t_cur.succ) =>
      ((A.weight t_cur u v).support.erase 0).biUnion Finsupp.support
    ∃ (G₁ : AcyclicPMC m) (φ₁ : Fin (G_prev.numAux + 2) → Fin (G₁.numAux + 2))
      (ψ₁ : Fin (G.numAux + 2) → Fin (G₁.numAux + 2))
      (pTerms dTerms : List (ℕ × Fin (G₁.numAux + 2)))
      (cShift : ℤ),
      PreservesAcyclic G_prev G₁ φ₁ ∧ G₁.entryBound ≤ B_bound ∧ 6 ≤ G₁.entryBound ∧
      (∀ y, G₁.valPoly (ψ₁ y) = G.valPoly y ∧
        (y ≠ ⟨G.numAux, by omega⟩ → ψ₁ y ≠ ⟨G₁.numAux, by omega⟩) ∧
        (y ≠ ⟨G.numAux + 1, by omega⟩ → ψ₁ y ≠ ⟨G₁.numAux + 1, by omega⟩)) ∧
      G₁.numAux ≤ G.numAux + 4 * s * vs.length ∧
      (pTerms.map Prod.fst).sum = (dTerms.map Prod.fst).sum ∧
      (pTerms.map Prod.fst).sum ≤ 3 * D_r *
        (vs.map fun v => (cInt v 0).natAbs +
          ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs).sum ∧
      cShift.natAbs ≤ 4 * D_r *
        (vs.map fun v => (cInt v 0).natAbs +
          ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs).sum ∧
      (dTerms.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₁.valPoly p.2).sum =
        C (((pTerms.map Prod.fst).sum : ℚ) / (D_next : ℚ)) -
        (pTerms.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₁.valPoly p.2).sum ∧
      (vs.map fun v => A.weight t_cur u v *
        (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly (posV v))).sum =
        C ((cShift : ℚ) / ((E * D_r : ℕ) : ℚ)) +
        C (K_t : ℚ) *
          (pTerms.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₁.valPoly p.2).sum := by
  intro D_next varsOf
  induction vs with
  | nil =>
    exact ⟨G, φ, id, [], [], 0, hPres, hGB, hG6, fun y => ⟨rfl, id, id⟩, by simp, rfl,
      by simp, by simp, by simp, by simp⟩
  | cons v vs' ihv =>
    obtain ⟨G₁, φ₁, ψ₁, pT, dT, cS, hPres₁, hGB₁, hG6₁, hψ₁, hnum₁, hsum_eq₁, hsum_le₁,
      hcS_le₁, hdual₁, heval₁⟩ := ihv
    let kList : List (Fin m) := (varsOf v).toList
    have hkList_len : kList.length ≤ s := by
      dsimp only [kList]; rw [Finset.length_toList]
      exact (affine_vars_card_le _ (A.weight_deg t_cur u v)).trans (hs v)
    let vPos := posV v
    let vNeg := negV v
    have hvB : (B_v v).natAbs ≤ D_r := (hVert v).1
    have hvPos_ne : vPos ≠ ⟨G_prev.numAux, by omega⟩ := (hVert v).2.1
    have hvNeg_ne : vNeg ≠ ⟨G_prev.numAux + 1, by omega⟩ := (hVert v).2.2.1
    have hvDual : G_prev.valPoly vNeg = 1 - G_prev.valPoly vPos := (hVert v).2.2.2
    have hEne : (E : ℚ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
    have hDne : (D_r : ℚ) ≠ 0 := by exact_mod_cast (show D_r ≠ 0 by omega)
    have hKne : (K_t : ℚ) ≠ 0 := by exact_mod_cast (show K_t ≠ 0 by omega)
    obtain ⟨G₂, φ₂, ψ₂, pK, dK, cK, hPres₂, hGB₂, hG6₂, hψ₂, hnum₂, hsum_eq₂, hsum_le₂,
      hcK_le₂, hdual₂, heval₂⟩ :=
      abp_build_ks G_prev G₁ φ₁ E D_r K_t B_bound (B_v v) vPos vNeg
        (A.weight t_cur u v) (cInt v) hPres₁ hGB₁ hG6₁ hvB hvPos_ne hvNeg_ne hvDual
        hE_pos hD_pos hKt_pos (hcInt_eq v) kList
    let c0Int : ℤ := cInt v 0
    let c0B : ℤ := c0Int * B_v v
    let w0 : ℕ := c0Int.natAbs * D_r
    let sh0 : ℤ := c0B + (if c0Int < 0 then c0Int * (D_r : ℤ) else 0)
    let pDst0 : Fin (G₂.numAux + 2) := if c0Int < 0 then φ₂ vNeg else φ₂ vPos
    let dDst0 : Fin (G₂.numAux + 2) := if c0Int < 0 then φ₂ vPos else φ₂ vNeg
    let pAll := (w0, pDst0) :: pK ++ pT.map fun p => (p.1, ψ₂ p.2)
    let dAll := (w0, dDst0) :: dK ++ dT.map fun p => (p.1, ψ₂ p.2)
    have hks_sum_nat : (kList.map fun k => (cInt v (Finsupp.single k 1)).natAbs).sum =
        ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
      change (Multiset.map (fun k => (cInt v (Finsupp.single k 1)).natAbs)
        (↑(varsOf v).toList)).sum = _
      rw [Finset.coe_toList]; rfl
    have hks_sum_poly :
        (kList.map fun k => C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) *
          X k * (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos)).sum =
        (∑ k ∈ varsOf v, C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) * X k) *
          (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos) := by
      have h1 : (kList.map fun k => C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) *
          X k * (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos)).sum =
          ∑ k ∈ varsOf v, C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) *
            X k * (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        change (Multiset.map
          (fun k => C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) * X k *
            (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos))
          ((varsOf v).toList : Multiset (Fin m))).sum = _
        rw [Finset.coe_toList]; rfl
      rw [h1, Finset.sum_mul]
    have hpT_sum : ((pT.map fun p => (p.1, ψ₂ p.2)).map
        fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum =
        (pT.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₁.valPoly p.2).sum := by
      simp only [List.map_map, Function.comp_def]
      congr 1; apply List.map_congr_left; intro p _; rw [(hψ₂ p.2).1]
    have hdT_sum : ((dT.map fun p => (p.1, ψ₂ p.2)).map
        fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum =
        (dT.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₁.valPoly p.2).sum := by
      simp only [List.map_map, Function.comp_def]
      congr 1; apply List.map_congr_left; intro p _; rw [(hψ₂ p.2).1]
    have hDnext_eq : (D_next : ℚ) = (K_t : ℚ) * ((E * D_r : ℕ) : ℚ) := by
      dsimp only [D_next]; push_cast; ring
    have hKt_div : ∀ z : ℕ, C (σ := Fin m) (K_t : ℚ) * C ((z : ℚ) / (D_next : ℚ)) =
        C ((z : ℚ) / ((E * D_r : ℕ) : ℚ)) := fun z => by
      rw [← map_mul]; congr 1; rw [hDnext_eq]; field_simp [hKne, hEne, hDne]
    refine ⟨G₂, φ₂, fun y => ψ₂ (ψ₁ y), pAll, dAll, sh0 + cK + cS,
      hPres₂, hGB₂, hG6₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      exact ⟨(hψ₂ (ψ₁ y)).1.trans (hψ₁ y).1,
        fun hy => (hψ₂ (ψ₁ y)).2.1 ((hψ₁ y).2.1 hy),
        fun hy => (hψ₂ (ψ₁ y)).2.2 ((hψ₁ y).2.2 hy)⟩
    · have h4k : 4 * kList.length ≤ 4 * s := Nat.mul_le_mul_left 4 hkList_len
      simp only [List.length_cons, Nat.mul_succ]; omega
    · simp only [pAll, dAll, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, hsum_eq₂, hsum_eq₁]
    · have hmap_pT : ((pT.map fun p => (p.1, ψ₂ p.2)).map Prod.fst).sum =
          (pT.map Prod.fst).sum := by simp [List.map_map, Function.comp_def]
      simp only [pAll, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hmap_pT]
      rw [hks_sum_nat] at hsum_le₂
      have hmul : 3 * D_r *
            (c0Int.natAbs + ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs +
              (vs'.map fun v => (cInt v 0).natAbs +
                ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs).sum) =
          3 * (c0Int.natAbs * D_r) +
          3 * D_r * (∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs) +
          3 * D_r * (vs'.map fun v => (cInt v 0).natAbs +
            ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs).sum := by ring
      dsimp only [w0, c0Int] at hmul ⊢; omega
    · simp only [List.map_cons, List.sum_cons, mul_add]
      rw [hks_sum_nat] at hcK_le₂
      have hsh0_le : sh0.natAbs ≤ 2 * D_r * c0Int.natAbs := by
        have hc0B : c0B.natAbs ≤ c0Int.natAbs * D_r := by
          dsimp only [c0B]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hvB
        have h2 : (if c0Int < 0 then c0Int * (D_r : ℤ) else 0).natAbs ≤
            c0Int.natAbs * D_r := by
          split_ifs
          · rw [Int.natAbs_mul, Int.natAbs_natCast]
          · exact Nat.zero_le _
        have h1 := Int.natAbs_add_le c0B (if c0Int < 0 then c0Int * (D_r : ℤ) else 0)
        have hmul : 2 * D_r * c0Int.natAbs = 2 * (c0Int.natAbs * D_r) := by ring
        dsimp only [sh0]; omega
      have htri : (sh0 + cK + cS).natAbs ≤ sh0.natAbs + cK.natAbs + cS.natAbs :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
      have h4c0 : 2 * D_r * c0Int.natAbs ≤ 4 * D_r * c0Int.natAbs :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right D_r (by decide))
      have h4k : 2 * D_r * (∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs) ≤
          4 * D_r * (∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right D_r (by decide))
      dsimp only [c0Int] at hsh0_le h4c0
      omega
    · have hdual₂' :
          (dK.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum =
          C (((pK.map Prod.fst).sum : ℚ) / (D_next : ℚ)) -
          (pK.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum := hdual₂
      have hmap_pT : ((pT.map fun p => (p.1, ψ₂ p.2)).map Prod.fst).sum =
          (pT.map Prod.fst).sum := by simp [List.map_map, Function.comp_def]
      simp only [dAll, pAll, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        hdT_sum, hpT_sum, hdual₂', hdual₁, hmap_pT]
      have hpd0 : G₂.valPoly dDst0 = 1 - G₂.valPoly pDst0 := by
        dsimp only [dDst0, pDst0]
        split_ifs <;> simp [hPres₂.1, hvDual]
      rw [hpd0]
      simp only [Nat.cast_add, add_div, map_add]
      ring
    · have heval₂' : (kList.map fun k =>
          C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) * X k *
            (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly vPos)).sum =
          C ((cK : ℚ) / ((E * D_r : ℕ) : ℚ)) +
          C (K_t : ℚ) *
            (pK.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₂.valPoly p.2).sum := heval₂
      simp only [pAll, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hpT_sum]
      have haff : A.weight t_cur u v = C ((A.weight t_cur u v).coeff 0) +
          ∑ k ∈ varsOf v, C ((A.weight t_cur u v).coeff (Finsupp.single k 1)) * X k :=
        affine_decomp (A.weight t_cur u v) (A.weight_deg t_cur u v)
      conv_lhs => rw [haff, add_mul]
      rw [heval₁, ← hks_sum_poly, heval₂']
      have hc0_eq : (A.weight t_cur u v).coeff 0 = (c0Int : ℚ) / (E : ℚ) := by
        have h := hcInt_eq v 0
        dsimp only [c0Int]; field_simp [hEne]; linarith
      rw [hc0_eq]
      simp only [Int.cast_add, add_div, map_add, mul_add, ← mul_assoc, hKt_div]
      have hc0_piece :
          C ((c0Int : ℚ) / (E : ℚ)) * C ((B_v v : ℚ) / (D_r : ℚ)) +
            C ((c0Int : ℚ) / (E : ℚ)) * G_prev.valPoly (posV v) =
          C ((sh0 : ℚ) / ((E * D_r : ℕ) : ℚ)) +
          C ((w0 : ℚ) / ((E * D_r : ℕ) : ℚ)) * G₂.valPoly pDst0 := by
        have hconst : C (σ := Fin m) ((c0Int : ℚ) / (E : ℚ)) *
              C ((B_v v : ℚ) / (D_r : ℚ)) =
            C ((c0B : ℚ) / ((E * D_r : ℕ) : ℚ)) := by
          rw [← map_mul]; congr 1; dsimp only [c0B]; push_cast; field_simp [hEne, hDne]
        have hlin : C (σ := Fin m) ((c0Int : ℚ) / (E : ℚ)) =
            C (((c0Int : ℚ) * (D_r : ℚ)) / ((E * D_r : ℕ) : ℚ)) := by
          congr 1; push_cast; field_simp [hEne, hDne]
        rw [hconst, hlin]
        by_cases hneg : c0Int < 0
        · have hw0_q : (w0 : ℚ) = -(c0Int : ℚ) * (D_r : ℚ) := by
            have hc : (c0Int.natAbs : ℤ) = -c0Int := by omega
            have : (w0 : ℤ) = (-c0Int) * (D_r : ℤ) := by dsimp only [w0]; rw [Nat.cast_mul, hc]
            exact_mod_cast this
          simp only [sh0, pDst0, hneg, ite_true, Int.cast_add, Int.cast_mul,
            Int.cast_natCast, add_div, map_add, hw0_q, hPres₂.1, hvDual, neg_mul, neg_div,
            map_neg, vPos]
          ring
        · have hw0_q : (w0 : ℚ) = (c0Int : ℚ) * (D_r : ℚ) := by
            have hc : (c0Int.natAbs : ℤ) = c0Int := by omega
            have : (w0 : ℤ) = c0Int * (D_r : ℤ) := by dsimp only [w0]; rw [Nat.cast_mul, hc]
            exact_mod_cast this
          simp only [sh0, pDst0, hneg, ite_false, add_zero, hw0_q, hPres₂.1, vPos]
      rw [hc0_piece]; ring

private theorem abp_build_one_vertex {m : ℕ} (A : ABP m) (t_cur : Fin A.numLayers)
    (G_prev G : AcyclicPMC m) (φ : Fin (G_prev.numAux + 2) → Fin (G.numAux + 2))
    (E N_r D_r K_t B_bound w s : ℕ) (u : Fin (A.layerWidth t_cur.castSucc))
    (cInt : Fin (A.layerWidth t_cur.succ) → (Fin m →₀ ℕ) → ℤ)
    (B_v : Fin (A.layerWidth t_cur.succ) → ℤ)
    (posV negV : Fin (A.layerWidth t_cur.succ) → Fin (G_prev.numAux + 2))
    (hPres : PreservesAcyclic G_prev G φ) (hGB : G.entryBound ≤ B_bound) (hG6 : 6 ≤ G.entryBound)
    (hE_pos : 1 ≤ E) (hD_pos : 1 ≤ D_r) (hD4 : 4 ∣ D_r) (hKt_pos : 1 ≤ K_t)
    (hw : A.layerWidth t_cur.succ ≤ w)
    (hs : ∀ v, (A.weight t_cur u v).support.card ≤ s)
    (hL1_le_Kt : 8 * (∑ v : Fin (A.layerWidth t_cur.succ),
      ((cInt v 0).natAbs + ∑ k ∈ ((A.weight t_cur u v).support.erase 0).biUnion Finsupp.support,
        (cInt v (Finsupp.single k 1)).natAbs)) ≤ K_t)
    (hBD_next : Nat.log 2 (K_t * E * D_r) + 2 ≤ B_bound)
    (hB6 : 6 ≤ B_bound)
    (hVert : ∀ v, (B_v v).natAbs ≤ D_r ∧ posV v ≠ ⟨G_prev.numAux, by omega⟩ ∧
      negV v ≠ ⟨G_prev.numAux + 1, by omega⟩ ∧
      G_prev.valPoly (negV v) = 1 - G_prev.valPoly (posV v) ∧
      A.layerEval t_cur.succ v =
        C (N_r : ℚ) * (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly (posV v)))
    (hcInt_eq : ∀ v α, (E : ℚ) * (A.weight t_cur u v).coeff α = (cInt v α : ℚ)) :
    let N_next := K_t * N_r
    let D_next := K_t * E * D_r
    ∃ (G' : AcyclicPMC m) (φ' : Fin (G_prev.numAux + 2) → Fin (G'.numAux + 2))
      (Bu : ℤ) (pIdx nIdx : Fin (G'.numAux + 2)),
      PreservesAcyclic G_prev G' φ' ∧ G'.entryBound ≤ B_bound ∧ 6 ≤ G'.entryBound ∧
      G'.numAux ≤ G.numAux + (4 * s * w + 2) ∧
      (∀ y : Fin (G.numAux + 2), ∃ y' : Fin (G'.numAux + 2),
        G'.valPoly y' = G.valPoly y ∧
        (y ≠ ⟨G.numAux, by omega⟩ → y' ≠ ⟨G'.numAux, by omega⟩) ∧
        (y ≠ ⟨G.numAux + 1, by omega⟩ → y' ≠ ⟨G'.numAux + 1, by omega⟩)) ∧
      Bu.natAbs ≤ D_next ∧
      pIdx = 0 ∧
      pIdx ≠ ⟨G'.numAux, by omega⟩ ∧
      nIdx ≠ ⟨G'.numAux + 1, by omega⟩ ∧
      G'.valPoly nIdx = 1 - G'.valPoly pIdx ∧
      A.layerEval t_cur.castSucc u =
        C (N_next : ℚ) * (C ((Bu : ℚ) / (D_next : ℚ)) + G'.valPoly pIdx) := by
  intro N_next D_next
  have hDnext_pos : 1 ≤ D_next := Nat.mul_pos (Nat.mul_pos hKt_pos hE_pos) hD_pos
  have hDnext_4 : 4 ∣ D_next := hD4.mul_left (K_t * E)
  let varsOf := fun v : Fin (A.layerWidth t_cur.succ) =>
    ((A.weight t_cur u v).support.erase 0).biUnion Finsupp.support
  let L1_u : ℕ := ∑ v : Fin (A.layerWidth t_cur.succ),
    ((cInt v 0).natAbs + ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs)
  let allV := List.finRange (A.layerWidth t_cur.succ)
  obtain ⟨G₁, φ₁, ψ₁, pT, dT, cS, hPres₁, hGB₁, hG6₁, hψ₁, hnum₁, hsum_eq₁, hsum_le₁,
    hcS_le₁, hdual₁, heval₁⟩ :=
    abp_build_vs A t_cur G_prev G φ E D_r K_t B_bound s u cInt B_v posV negV
      hPres hGB hG6 hE_pos hD_pos hKt_pos hs
      (fun v => ⟨(hVert v).1, (hVert v).2.1, (hVert v).2.2.1, (hVert v).2.2.2.1⟩) hcInt_eq allV
  have hallV_L1 : (allV.map fun v => (cInt v 0).natAbs +
      ∑ k ∈ varsOf v, (cInt v (Finsupp.single k 1)).natAbs).sum = L1_u := by
    dsimp only [allV, L1_u]; rw [← Fin.sum_univ_def]
  rw [hallV_L1] at hsum_le₁ hcS_le₁
  have hsum_pT : 2 * (pT.map Prod.fst).sum ≤ D_next := by
    dsimp only [D_next]
    have h2 : 2 * (pT.map Prod.fst).sum ≤ 6 * D_r * L1_u := by
      calc 2 * (pT.map Prod.fst).sum ≤ 2 * (3 * D_r * L1_u) := Nat.mul_le_mul_left 2 hsum_le₁
        _ = 6 * D_r * L1_u := by ring
    have h3 : 6 * D_r * L1_u ≤ K_t * E * D_r := by
      have h1 : 6 * L1_u ≤ K_t * E := by
        calc 6 * L1_u ≤ K_t := by dsimp only [L1_u, varsOf]; omega
          _ ≤ K_t * E := Nat.le_mul_of_pos_right K_t hE_pos
      calc 6 * D_r * L1_u = (6 * L1_u) * D_r := by ring
        _ ≤ (K_t * E) * D_r := Nat.mul_le_mul_right D_r h1
    exact h2.trans h3
  have hsum_dT : 2 * (dT.map Prod.fst).sum ≤ D_next := by rwa [← hsum_eq₁]
  let G₂ := G₁.addConvexState D_next hDnext_pos hDnext_4 true dT hsum_dT B_bound hGB₁ hBD_next
  let pT_lift : List (ℕ × Fin (G₂.numAux + 2)) := pT.map fun p => (p.1, p.2.succ)
  have hsum_pT_lift : 2 * (pT_lift.map Prod.fst).sum ≤ D_next := by
    simpa [pT_lift, List.map_map, Function.comp_def] using hsum_pT
  let G₃ := G₂.addConvexState D_next hDnext_pos hDnext_4 false pT_lift hsum_pT_lift
    B_bound le_rfl hBD_next
  have hPres₃ : PreservesAcyclic G_prev G₃ (fun x => (φ₁ x).succ.succ) :=
    ⟨fun x => hPres₁.1 x,
     fun x hx h => hPres₁.2.1 x hx
       (Fin.ext (Nat.succ_inj.mp (Nat.succ_inj.mp (congrArg Fin.val h)))),
     fun x hx h => hPres₁.2.2 x hx
       (Fin.ext (Nat.succ_inj.mp (Nat.succ_inj.mp (congrArg Fin.val h))))⟩
  have hG₃_val_p : G₃.valPoly 0 = C ((1 : ℚ) / 4) +
      (pT.map fun p => C ((p.1 : ℚ) / (D_next : ℚ)) * G₁.valPoly p.2).sum := by
    have h := G₂.addConvexState_valPoly_zero D_next hDnext_pos hDnext_4 false pT_lift
      hsum_pT_lift B_bound le_rfl hBD_next
    simp only [Bool.false_eq_true, ite_false] at h
    change G₃.valPoly 0 = _
    rw [h]
    congr 1
    dsimp only [pT_lift]
    rw [List.map_map]
    rfl
  have hG₃_val_n : G₃.valPoly (Fin.succ 0) = 1 - G₃.valPoly 0 := by
    change G₂.valPoly 0 = 1 - G₃.valPoly 0
    have h := G₁.addConvexState_valPoly_zero D_next hDnext_pos hDnext_4 true dT hsum_dT
      B_bound hGB₁ hBD_next
    simp only [ite_true] at h
    rw [h, hdual₁, hG₃_val_p, hsum_eq₁, map_sub]
    have h34 : C (σ := Fin m) ((3 : ℚ) / 4) + C ((1 : ℚ) / 4) = 1 := by
      rw [← map_add]; norm_num
    linear_combination h34
  let q4_next : ℕ := D_next / 4
  have h4q_next : 4 * q4_next = D_next := by
    obtain ⟨k, hk⟩ := hDnext_4; dsimp only [q4_next]; omega
  let Bu : ℤ := cS - (q4_next : ℤ)
  have hBu_le : Bu.natAbs ≤ D_next := by
    have hcS_half : 2 * cS.natAbs ≤ D_next := by
      dsimp only [D_next]
      have h1 : 8 * L1_u ≤ K_t * E := hL1_le_Kt.trans (Nat.le_mul_of_pos_right K_t hE_pos)
      have h2 : 8 * D_r * L1_u = 2 * (4 * D_r * L1_u) := by ring
      calc 2 * cS.natAbs ≤ 8 * D_r * L1_u := by omega
        _ = (8 * L1_u) * D_r := by ring
        _ ≤ (K_t * E) * D_r := Nat.mul_le_mul_right D_r h1
    have h1 := Int.natAbs_sub_le cS (q4_next : ℤ)
    rw [Int.natAbs_natCast] at h1; omega
  have hEval_u : A.layerEval t_cur.castSucc u =
      C (N_next : ℚ) * (C ((Bu : ℚ) / (D_next : ℚ)) + G₃.valPoly 0) := by
    rw [A.layerEval_castSucc]
    have hsum_v : (∑ v : Fin (A.layerWidth t_cur.succ),
        A.weight t_cur u v * A.layerEval t_cur.succ v) =
        C (N_r : ℚ) * (allV.map fun v => A.weight t_cur u v *
          (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly (posV v))).sum := by
      have hterm : ∀ v : Fin (A.layerWidth t_cur.succ),
          A.weight t_cur u v * A.layerEval t_cur.succ v =
          C (N_r : ℚ) * (A.weight t_cur u v *
            (C ((B_v v : ℚ) / (D_r : ℚ)) + G_prev.valPoly (posV v))) := by
        intro v; rw [(hVert v).2.2.2.2]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Fin.sum_univ_def]
    rw [hsum_v, heval₁, hG₃_val_p]
    have hDne' : (D_next : ℚ) ≠ 0 := by exact_mod_cast (show D_next ≠ 0 by omega)
    have hEne' : (E : ℚ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
    have hDrne' : (D_r : ℚ) ≠ 0 := by exact_mod_cast (show D_r ≠ 0 by omega)
    have hKne' : (K_t : ℚ) ≠ 0 := by exact_mod_cast (show K_t ≠ 0 by omega)
    have hBu_rat : (K_t : ℚ) * ((Bu : ℚ) / (D_next : ℚ) + (1 : ℚ) / 4) =
        (cS : ℚ) / ((E * D_r : ℕ) : ℚ) := by
      have h4q' : (4 : ℚ) * (q4_next : ℚ) = (D_next : ℚ) := by exact_mod_cast h4q_next
      dsimp only [Bu, D_next] at h4q' ⊢; push_cast at h4q' ⊢
      field_simp [hKne', hEne', hDrne']; linarith
    have hBu_C : C (σ := Fin m) (K_t : ℚ) *
          (C ((Bu : ℚ) / (D_next : ℚ)) + C ((1 : ℚ) / 4)) =
        C ((cS : ℚ) / ((E * D_r : ℕ) : ℚ)) := by
      rw [← map_add, ← map_mul, hBu_rat]
    have hN_C : C (σ := Fin m) (N_next : ℚ) = C (N_r : ℚ) * C (K_t : ℚ) := by
      dsimp only [N_next]; push_cast; rw [map_mul, mul_comm]
    rw [hN_C]
    linear_combination -C (N_r : ℚ) * hBu_C
  refine ⟨G₃, fun x => (φ₁ x).succ.succ, Bu, 0, Fin.succ 0, hPres₃, le_rfl,
    by change 6 ≤ B_bound; exact hB6, ?_, ?_, hBu_le, rfl, ?_, ?_, hG₃_val_n, hEval_u⟩
  · have hallV_len : allV.length = A.layerWidth t_cur.succ := List.length_finRange
    change G₁.numAux + 2 ≤ G.numAux + (4 * s * w + 2)
    rw [hallV_len] at hnum₁
    have : 4 * s * A.layerWidth t_cur.succ ≤ 4 * s * w := Nat.mul_le_mul_left (4 * s) hw
    omega
  · intro y
    have hG3_n : G₃.numAux = G₁.numAux + 2 := rfl
    exact ⟨(ψ₁ y).succ.succ, (hψ₁ y).1,
      fun hy h => (hψ₁ y).2.1 hy (Fin.ext (by
        have := congrArg Fin.val h; simp [hG3_n] at this; omega)),
      fun hy h => (hψ₁ y).2.2 hy (Fin.ext (by
        have := congrArg Fin.val h; simp [hG3_n] at this; omega))⟩
  · intro h; have := congrArg Fin.val h
    have hG3_n : G₃.numAux = G₁.numAux + 2 := rfl
    simp [hG3_n] at this
  · intro h; have := congrArg Fin.val h
    have h1 : (Fin.succ (0 : Fin (G₃.numAux + 1))).val = 1 := rfl
    have h2 : G₃.numAux = G₁.numAux + 2 := rfl
    rw [h1, Fin.val_mk, h2] at this
    omega

/-! ### Lemma 2 (`lem:ind-constr`, `main.tex:480–564`) -/

/-- **Lemma 2 (`lem:ind-constr`, `main.tex:480–482`)**: For any algebraic branching program
`A : ABP m` of width `w = A.width`, edge support bound `s = A.maxEdgeSupport`, and edge
representation size bound `R = A.maxEdgeRepSize`, there exist `N > 0`, `β : ℚ`, and a simple
well-formed acyclic pMC `M : ParametricMC m n` such that:
* `A.eval = C β + C (N : ℚ) * M.valueNum 0` and `M.valueDen = 1` (hence
  `evalReal A.eval v = β + N * M.valueFunction 0 v` for every valuation `v`),
* state count `n ≤ (4 * s * w + 2) * A.size + m + 2`,
* polynomial bitsize bounds on `N`, `β`, and every transition polynomial `M.P i j` in
  `A.size`, `w`, `s`, and `R`. -/
theorem lem_ind_constr {m : ℕ} (A : ABP m) :
    let w := A.width
    let s := A.maxEdgeSupport
    let R := A.maxEdgeRepSize
    let bits := 20 * (A.numLayers + 1) * ((w + 1) ^ 2 * (s + 1) * (R + 2) + 2)
    ∃ (N : ℕ) (β : ℚ) (n : ℕ) (M : ParametricMC m n),
      0 < N ∧
      M.IsSimple ∧
      M.IsWellFormed ∧
      M.valueDen = 1 ∧
      A.eval = C β + C (N : ℚ) * M.valueNum ⟨0, by have := M.hn; omega⟩ ∧
      (∀ v : Fin m → ℝ,
        evalReal A.eval v = (β : ℝ) + (N : ℝ) * M.valueFunction ⟨0, by have := M.hn; omega⟩ v) ∧
      n ≤ (4 * s * w + 2) * A.size + m + 2 ∧
      bitLen N ≤ bits ∧
      bitLen β.num.natAbs ≤ bits ∧
      bitLen β.den ≤ bits ∧
      (∀ i j : Fin n, polyRepSize (M.P i j) ≤ bits) := by
  classical
  intro w s R bits
  -- Per-layer inductive invariant from sink (`r = 0`, `t = L`) backward to source (`r = L`, `t =
  -- 0`).
  let L := A.numLayers
  let stepBits := 6 * (w + 1) ^ 2 * (s + 1) * (R + 2) + 12
  have hStepInv : ∀ r : ℕ, r ≤ L →
      let t : Fin (L + 1) := ⟨L - r, by omega⟩
      let layerSum :=
        ∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) => L - r ≤ k.val), A.layerWidth k
      ∃ (G : AcyclicPMC m) (N_r D_r : ℕ)
        (B_r : Fin (A.layerWidth t) → ℤ)
        (posIdx negIdx : Fin (A.layerWidth t) → Fin (G.numAux + 2)),
        1 ≤ N_r ∧ 1 ≤ D_r ∧ 4 ∣ D_r ∧
        G.numAux ≤ m + (4 * s * w + 2) * layerSum ∧
        N_r ≤ 2 ^ (r * stepBits) ∧
        D_r ≤ 2 ^ ((r + 1) * stepBits) ∧
        G.entryBound ≤ (r + 1) * stepBits + 6 ∧
        (∀ u : Fin (A.layerWidth t), u.val + 1 = A.layerWidth t → posIdx u = 0) ∧
        (∀ u : Fin (A.layerWidth t),
          (B_r u).natAbs ≤ D_r ∧
          posIdx u ≠ ⟨G.numAux, by omega⟩ ∧
          negIdx u ≠ ⟨G.numAux + 1, by omega⟩ ∧
          G.valPoly (negIdx u) = 1 - G.valPoly (posIdx u) ∧
          A.layerEval t u =
            C (N_r : ℚ) * (C ((B_r u : ℚ) / (D_r : ℚ)) + G.valPoly (posIdx u))) := by
    intro r hr
    induction r with
    | zero =>
      -- Base layer `t = Fin.last L` (`A.layerWidth t = 1`, `A.layerEval t u = 1`).
      let G0 := AcyclicPMC.initGuards m
      -- Prepend `s̲` (dual, val `3/4`) and `s̄` (primal, val `1/4`) with `D_0 = 4`, `N_0 = 1`, `B =
      -- 3`.
      let G1 := G0.addConvexState 4 (by decide) ⟨1, rfl⟩ true [] (by simp) 6 le_rfl (by decide)
      let G2 := G1.addConvexState 4 (by decide) ⟨1, rfl⟩ false [] (by simp) 6 le_rfl (by decide)
      have hG2_num : G2.numAux = m + 2 := rfl
      have hG2_v0 : G2.valPoly 0 = C ((1 : ℚ) / 4) := by
        simpa using G1.addConvexState_valPoly_zero 4 (by decide) ⟨1,
          rfl⟩ false [] (by simp) 6 le_rfl
          (by decide)
      have hG2_v1 : G2.valPoly (Fin.succ 0) = C ((3 : ℚ) / 4) := by
        change G1.valPoly 0 = C ((3 : ℚ) / 4)
        simpa using G0.addConvexState_valPoly_zero 4 (by decide) ⟨1, rfl⟩ true [] (by simp) 6 le_rfl
          (by decide)
      have hL_eq : (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (by simp [Fin.val_last])
      have hwL : A.layerWidth ⟨L - 0, by omega⟩ = 1 := by rw [hL_eq]; exact A.sink_width
      have hlayerSum_ge : 1 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) => L - 0 ≤ k.val),
          A.layerWidth k := by
        calc 1 = A.layerWidth ⟨L - 0, by omega⟩ := hwL.symm
          _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      refine ⟨G2, 1, 4, fun _ => 3, fun _ => 0, fun _ => Fin.succ 0, le_rfl, by decide, ⟨1, rfl⟩,
        ?_, by simp, ?_, ?_, fun _ _ => rfl, fun u => ?_⟩
      · have hge2 : 2 ≤ (4 * s * w + 2) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) => L - 0 ≤ k.val), A.layerWidth k := by
          calc 2 ≤ 4 * s * w + 2 := Nat.le_add_left 2 _
            _ = (4 * s * w + 2) * 1 := (mul_one _).symm
            _ ≤ (4 * s * w + 2) * _ := Nat.mul_le_mul_left _ hlayerSum_ge
        omega
      · have : 2 ≤ stepBits := by dsimp only [stepBits]; omega
        calc (4 : ℕ) = 2 ^ 2 := by decide
          _ ≤ 2 ^ ((0 + 1) * stepBits) := Nat.pow_le_pow_right (by decide) (by omega)
      · change 6 ≤ (0 + 1) * stepBits + 6; omega
      · refine ⟨by simp, by intro h; have h1 := congrArg Fin.val h; change 0 = m + 2 at h1; omega,
          by intro h; have h1 := congrArg Fin.val h; change 1 = m + 2 + 1 at h1; omega,
          ?_, ?_⟩
        · rw [hG2_v1, hG2_v0]; rw [← map_one (C (R := ℚ) (σ :=
          Fin m)), ← map_sub]; congr 1; norm_num
        · have hev : A.layerEval ⟨L - 0, by omega⟩ u = 1 := by
            have hgen : ∀ (s0 : Fin (L + 1)) (hs0 : s0 = Fin.last L) (u0 : Fin (A.layerWidth s0)),
                A.layerEval s0 u0 = 1 := fun s0 hs0 => by subst hs0; exact A.layerEval_last
            exact hgen _ hL_eq u
          rw [hev, hG2_v0]
          simp only [Nat.cast_one, Int.cast_ofNat, Nat.cast_ofNat]
          rw [← map_add]; norm_num
    | succ r ih =>
      obtain ⟨G_prev, N_r, D_r, B_r, posPrev, negPrev, hN_pos, hD_pos, hD4, hG_num, hN_le, hD_le,
        hB_prev, -, hVertPrev⟩ := ih (by omega)
      let t_cur : Fin L := ⟨L - (r + 1), by omega⟩
      have ht_cast : t_cur.castSucc = (⟨L - (r + 1), by omega⟩ : Fin (L + 1)) := Fin.ext rfl
      have ht_succ : t_cur.succ = (⟨L - r, by omega⟩ : Fin (L + 1)) :=
        Fin.ext (by simp [t_cur]; omega)
      -- Transport previous-layer data from `⟨L - r, _⟩` to `t_cur.succ`.
      let castV (v : Fin (A.layerWidth t_cur.succ)) : Fin (A.layerWidth ⟨L - r, by omega⟩) :=
        ⟨v.val, by rw [← ht_succ]; exact v.isLt⟩
      -- Common denominator `E` of all edge weights at layer `t_cur`.
      let E : ℕ := ∏ u : Fin (A.layerWidth t_cur.castSucc), ∏ v : Fin (A.layerWidth t_cur.succ),
        ∏ α ∈ (A.weight t_cur u v).support, ((A.weight t_cur u v).coeff α).den
      have hE_pos : 1 ≤ E := Finset.one_le_prod fun u _ => Finset.one_le_prod fun v _ =>
        Finset.one_le_prod fun α _ => ((A.weight t_cur u v).coeff α).pos
      have hE_dvd : ∀ u v α, ((A.weight t_cur u v).coeff α).den ∣ E := fun u v α => by
        by_cases hα : α ∈ (A.weight t_cur u v).support
        · have h1 := Finset.dvd_prod_of_mem
            (fun β => ((A.weight t_cur u v).coeff β).den) hα
          have h2 := Finset.dvd_prod_of_mem
            (fun v' => ∏ β ∈ (A.weight t_cur u v').support, ((A.weight t_cur u v').coeff β).den)
            (Finset.mem_univ v)
          have h3 := Finset.dvd_prod_of_mem
            (fun u' => ∏ v' : Fin (A.layerWidth t_cur.succ),
              ∏ β ∈ (A.weight t_cur u' v').support, ((A.weight t_cur u' v').coeff β).den)
            (Finset.mem_univ u)
          exact h1.trans (h2.trans h3)
        · rw [MvPolynomial.notMem_support_iff.mp hα]; exact one_dvd E
      have hE_le : E ≤ 2 ^ ((w + 1) ^ 2 * (s + 1) * (R + 2)) := by
        have hw1 : A.layerWidth t_cur.castSucc ≤ w := A.layerWidth_le_width t_cur.castSucc
        have hw2 : A.layerWidth t_cur.succ ≤ w := A.layerWidth_le_width t_cur.succ
        have hden_le : ∀ u v, ∏ α ∈ (A.weight t_cur u v).support,
          ((A.weight t_cur u v).coeff α).den ≤
            2 ^ ((s + 1) * (R + 2)) := fun u v => by
          have hs_le : (A.weight t_cur u v).support.card ≤ s :=
            A.support_card_le_maxEdgeSupport t_cur u v
          have hR_le : polyRepSize (A.weight t_cur u v) ≤ R :=
            A.polyRepSize_le_maxEdgeRepSize t_cur u v
          calc ∏ α ∈ (A.weight t_cur u v).support, ((A.weight t_cur u v).coeff α).den
              ≤ ∏ _α ∈ (A.weight t_cur u v).support, 2 ^ (R + 2) := by
                refine Finset.prod_le_prod fun α hα => ?_
                have hmc : ((A.weight t_cur u v).coeff α).den ≤ maxCoeff (A.weight t_cur u v) :=
                  den_le_maxCoeff hα
                have hlog : Nat.log 2 (maxCoeff (A.weight t_cur u v)) + 2 ≤ R := by
                  have := hR_le; rw [polyRepSize_eq_mul] at this
                  have h1 : 1 ≤ (A.weight t_cur u v).support.card *
                      (A.weight t_cur u v).totalDegree + 1 :=
                    Nat.le_add_left 1 _
                  nlinarith
                calc ((A.weight t_cur u v).coeff α).den
                    ≤ maxCoeff (A.weight t_cur u v) := hmc
                  _ ≤ 2 ^ (Nat.log 2 (maxCoeff (A.weight t_cur u v)) + 1) :=
                      (Nat.lt_pow_succ_log_self (by decide) _).le
                  _ ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 2 ^ ((A.weight t_cur u v).support.card * (R + 2)) := by
                rw [Finset.prod_const, ← pow_mul, mul_comm]
            _ ≤ 2 ^ ((s + 1) * (R + 2)) :=
                Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
        calc E ≤ ∏ _u : Fin (A.layerWidth t_cur.castSucc),
              ∏ _v : Fin (A.layerWidth t_cur.succ), 2 ^ ((s + 1) * (R + 2)) :=
            Finset.prod_le_prod fun u _ =>
              Finset.prod_le_prod fun v _ => hden_le u v
          _ = 2 ^ (A.layerWidth t_cur.castSucc * A.layerWidth t_cur.succ * ((s + 1) * (R +
            2))) := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
              congr 1; ring
          _ ≤ 2 ^ ((w + 1) ^ 2 * (s + 1) * (R + 2)) := by
              refine Nat.pow_le_pow_right (by decide) ?_
              have hww : A.layerWidth t_cur.castSucc * A.layerWidth t_cur.succ ≤ (w + 1) ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
              calc A.layerWidth t_cur.castSucc * A.layerWidth t_cur.succ * ((s + 1) * (R + 2))
                  ≤ (w + 1) ^ 2 * ((s + 1) * (R + 2)) := Nat.mul_le_mul_right _ hww
                _ = (w + 1) ^ 2 * (s + 1) * (R + 2) := by ring
      -- Integer scaled coefficients `cInt u v α : ℤ` satisfying `E * coeff α = cInt u v α`.
      let cInt (u : Fin (A.layerWidth t_cur.castSucc)) (v : Fin (A.layerWidth t_cur.succ))
          (α : Fin m →₀ ℕ) : ℤ :=
        ((E / ((A.weight t_cur u v).coeff α).den : ℕ) : ℤ) * ((A.weight t_cur u v).coeff α).num
      have hcInt_eq : ∀ u v α, (E : ℚ) * (A.weight t_cur u v).coeff α = (cInt u v α : ℚ) := by
        intro u v α
        let c : ℚ := (A.weight t_cur u v).coeff α
        have hdvd : c.den ∣ E := hE_dvd u v α
        have hden_ne : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
        have hmulE : E / c.den * c.den = E := Nat.div_mul_cancel hdvd
        have hmulE' : ((E / c.den : ℕ) : ℚ) * (c.den : ℚ) = (E : ℚ) := by exact_mod_cast hmulE
        dsimp only [cInt]
        change (E : ℚ) * c = ((((E / c.den : ℕ) : ℤ) * c.num : ℤ) : ℚ)
        rw [Int.cast_mul, Int.cast_natCast]
        conv_lhs => rw [← c.num_div_den]
        field_simp [hden_ne]
        rw [← hmulE']; ring
      have hcInt_le : ∀ u v α, (cInt u v α).natAbs ≤ E * 2 ^ (R + 2) := fun u v α => by
        dsimp only [cInt]
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hq : E / ((A.weight t_cur u v).coeff α).den ≤ E := Nat.div_le_self _ _
        have hnum : ((A.weight t_cur u v).coeff α).num.natAbs ≤ 2 ^ (R + 2) := by
          have h1 := num_natAbs_le_maxCoeff (A.weight t_cur u v) α
          have hR_le : polyRepSize (A.weight t_cur u v) ≤ R :=
            A.polyRepSize_le_maxEdgeRepSize t_cur u v
          have hlog : Nat.log 2 (maxCoeff (A.weight t_cur u v)) + 2 ≤ R := by
            rw [polyRepSize_eq_mul] at hR_le
            have : 1 ≤ (A.weight t_cur u v).support.card * (A.weight t_cur u v).totalDegree + 1 :=
              Nat.le_add_left 1 _
            nlinarith
          calc ((A.weight t_cur u v).coeff α).num.natAbs
              ≤ maxCoeff (A.weight t_cur u v) := h1
            _ ≤ 2 ^ (Nat.log 2 (maxCoeff (A.weight t_cur u v)) + 1) :=
                (Nat.lt_pow_succ_log_self (by decide) _).le
            _ ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mul_le_mul hq hnum
      -- Layer-wide integer scaling factor `K_t`:
      -- `K_t = 8 * (1 + ∑ u, ∑ v, (cInt u v 0).natAbs + ∑ k ∈ vars(u, v), (cInt u v (single k
      -- 1)).natAbs)`
      let varsOf (u : Fin (A.layerWidth t_cur.castSucc)) (v : Fin (A.layerWidth t_cur.succ)) :
          Finset (Fin m) := ((A.weight t_cur u v).support.erase 0).biUnion Finsupp.support
      let L1_u (u : Fin (A.layerWidth t_cur.castSucc)) : ℕ :=
        ∑ v : Fin (A.layerWidth t_cur.succ),
          ((cInt u v 0).natAbs + ∑ k ∈ varsOf u v, (cInt u v (Finsupp.single k 1)).natAbs)
      let K_t : ℕ := 8 * (1 + ∑ u : Fin (A.layerWidth t_cur.castSucc), L1_u u)
      have hKt_pos : 1 ≤ K_t := by dsimp only [K_t]; omega
      let N_next : ℕ := K_t * N_r
      let D_next : ℕ := K_t * E * D_r
      have hNnext_pos : 1 ≤ N_next := Nat.mul_pos hKt_pos hN_pos
      have hDnext_pos : 1 ≤ D_next := Nat.mul_pos (Nat.mul_pos hKt_pos hE_pos) hD_pos
      have hDnext_4 : 4 ∣ D_next := hD4.mul_left (K_t * E)
      -- Bound `K_t` and `K_t * E` by `2 ^ stepBits`.
      have hKt_le : K_t * E ≤ 2 ^ stepBits := by
        have hL1_le : ∀ u, L1_u u ≤ (w + 1) * (s + 1) * (E * 2 ^ (R + 2)) := fun u => by
          have hw2 : A.layerWidth t_cur.succ ≤ w := A.layerWidth_le_width t_cur.succ
          calc L1_u u ≤ ∑ _v : Fin (A.layerWidth t_cur.succ), (s + 1) * (E * 2 ^ (R + 2)) := by
                refine Finset.sum_le_sum fun v _ => ?_
                have hvc : (varsOf u v).card ≤ s :=
                  (affine_vars_card_le _ (A.weight_deg t_cur u v)).trans
                    (A.support_card_le_maxEdgeSupport t_cur u v)
                have hsumk : ∑ k ∈ varsOf u v, (cInt u v (Finsupp.single k 1)).natAbs ≤
                    s * (E * 2 ^ (R + 2)) := by
                  calc ∑ k ∈ varsOf u v, (cInt u v (Finsupp.single k 1)).natAbs
                      ≤ ∑ _k ∈ varsOf u v, (E * 2 ^ (R + 2)) :=
                        Finset.sum_le_sum fun k _ => hcInt_le u v _
                    _ = (varsOf u v).card * (E * 2 ^ (R + 2)) := by simp
                    _ ≤ s * (E * 2 ^ (R + 2)) := Nat.mul_le_mul_right _ hvc
                have h0 := hcInt_le u v 0
                have hadd : (s + 1) * (E * 2 ^ (R + 2)) =
                  E * 2 ^ (R + 2) + s * (E * 2 ^ (R + 2)) := by
                  ring
                omega
            _ = A.layerWidth t_cur.succ * ((s + 1) * (E * 2 ^ (R + 2))) := by simp
            _ ≤ (w + 1) * ((s + 1) * (E * 2 ^ (R + 2))) := Nat.mul_le_mul_right _ (by omega)
            _ = (w + 1) * (s + 1) * (E * 2 ^ (R + 2)) := by ring
        have hsum_L1 : ∑ u : Fin (A.layerWidth t_cur.castSucc), L1_u u ≤
            (w + 1) ^ 2 * (s + 1) * (E * 2 ^ (R + 2)) := by
          have hw1 : A.layerWidth t_cur.castSucc ≤ w := A.layerWidth_le_width t_cur.castSucc
          calc ∑ u : Fin (A.layerWidth t_cur.castSucc), L1_u u
              ≤ ∑ _u : Fin (A.layerWidth t_cur.castSucc),
                  (w + 1) * (s + 1) * (E * 2 ^ (R + 2)) := Finset.sum_le_sum fun u _ => hL1_le u
            _ = A.layerWidth t_cur.castSucc * ((w + 1) * (s + 1) * (E * 2 ^ (R + 2))) := by simp
            _ ≤ (w + 1) * ((w + 1) * (s + 1) * (E * 2 ^ (R + 2))) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (w + 1) ^ 2 * (s + 1) * (E * 2 ^ (R + 2)) := by ring
        have h1_le : 1 ≤ (w + 1) ^ 2 * (s + 1) * (E * 2 ^ (R + 2)) :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos w) 2) (Nat.succ_pos s))
            (Nat.mul_pos hE_pos (Nat.two_pow_pos _))
        have hKt_raw : K_t ≤ 16 * (w + 1) ^ 2 * (s + 1) * E * 2 ^ (R + 2) := by
          have hadd : 1 + ∑ u : Fin (A.layerWidth t_cur.castSucc), L1_u u ≤
              2 * ((w + 1) ^ 2 * (s + 1) * (E * 2 ^ (R + 2))) := by omega
          calc K_t = 8 * (1 + ∑ u : Fin (A.layerWidth t_cur.castSucc), L1_u u) := rfl
            _ ≤ 8 * (2 * ((w + 1) ^ 2 * (s + 1) * (E * 2 ^ (R + 2)))) :=
                Nat.mul_le_mul_left 8 hadd
            _ = 16 * (w + 1) ^ 2 * (s + 1) * E * 2 ^ (R + 2) := by ring
        have hpoly_pow : (w + 1) ^ 2 * (s + 1) ≤ 2 ^ ((w + 1) ^ 2 * (s + 1)) :=
          Nat.le_of_lt Nat.lt_two_pow_self
        have hE2 : E * E ≤ 2 ^ (2 * ((w + 1) ^ 2 * (s + 1) * (R + 2))) := by
          calc E * E ≤ 2 ^ ((w + 1) ^ 2 * (s + 1) * (R + 2)) *
                2 ^ ((w + 1) ^ 2 * (s + 1) * (R + 2)) := Nat.mul_le_mul hE_le hE_le
            _ = 2 ^ (2 * ((w + 1) ^ 2 * (s + 1) * (R + 2))) := by rw [← pow_add, two_mul]
        calc K_t * E ≤ (16 * (w + 1) ^ 2 * (s + 1) * E * 2 ^ (R + 2)) * E :=
              Nat.mul_le_mul_right E hKt_raw
          _ = 16 * ((w + 1) ^ 2 * (s + 1)) * (E * E) * 2 ^ (R + 2) := by ring
          _ ≤ 2 ^ 4 * 2 ^ ((w + 1) ^ 2 * (s + 1)) *
                2 ^ (2 * ((w + 1) ^ 2 * (s + 1) * (R + 2))) * 2 ^ (R + 2) := by
              refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hpoly_pow) hE2) le_rfl
          _ = 2 ^ (4 + (w + 1) ^ 2 * (s + 1) + 2 * ((w + 1) ^ 2 * (s + 1) * (R + 2)) + (R +
            2)) := by
              rw [← pow_add, ← pow_add, ← pow_add]
          _ ≤ 2 ^ stepBits := by
              refine Nat.pow_le_pow_right (by decide) ?_
              set X := (w + 1) ^ 2 * (s + 1) * (R + 2)
              have h1 : (w + 1) ^ 2 * (s + 1) ≤ X := Nat.le_mul_of_pos_right _ (by omega)
              have h2 : R + 2 ≤ X :=
                Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (Nat.succ_pos w) 2) (Nat.succ_pos s))
              have hsb : stepBits = 6 * X + 12 := by dsimp only [stepBits, X]; ring
              rw [hsb]; omega
      have hNnext_le : N_next ≤ 2 ^ ((r + 1) * stepBits) := by
        have hK1 : K_t ≤ 2 ^ stepBits := (Nat.le_mul_of_pos_right K_t hE_pos).trans hKt_le
        calc N_next = K_t * N_r := rfl
          _ ≤ 2 ^ stepBits * 2 ^ (r * stepBits) := Nat.mul_le_mul hK1 hN_le
          _ = 2 ^ ((r + 1) * stepBits) := by rw [← pow_add, Nat.succ_mul, add_comm]
      have hDnext_le : D_next ≤ 2 ^ ((r + 1 + 1) * stepBits) := by
        calc D_next = (K_t * E) * D_r := rfl
          _ ≤ 2 ^ stepBits * 2 ^ ((r + 1) * stepBits) := Nat.mul_le_mul hKt_le hD_le
          _ = 2 ^ ((r + 1 + 1) * stepBits) := by
              rw [← pow_add, show stepBits + (r + 1) * stepBits = (r + 1 + 1) * stepBits by ring]
      let B_bound := (r + 1 + 1) * stepBits + 6
      have hBD_next : Nat.log 2 D_next + 2 ≤ B_bound := by
        have h1 : Nat.log 2 D_next ≤ (r + 1 + 1) * stepBits := by
          calc Nat.log 2 D_next ≤ Nat.log 2 (2 ^ ((r + 1 + 1) * stepBits)) :=
                Nat.log_mono_right hDnext_le
            _ = (r + 1 + 1) * stepBits := Nat.log_pow (by decide) _
        dsimp only [B_bound]; omega
      let Preserves (G : AcyclicPMC m) (φ : Fin (G_prev.numAux + 2) → Fin (G.numAux + 2)) : Prop :=
        PreservesAcyclic G_prev G φ
      have hVertCast : ∀ v : Fin (A.layerWidth t_cur.succ),
          (B_r (castV v)).natAbs ≤ D_r ∧
          posPrev (castV v) ≠ ⟨G_prev.numAux, by omega⟩ ∧
          negPrev (castV v) ≠ ⟨G_prev.numAux + 1, by omega⟩ ∧
          G_prev.valPoly (negPrev (castV v)) = 1 - G_prev.valPoly (posPrev (castV v)) ∧
          A.layerEval t_cur.succ v =
            C (N_r : ℚ) * (C ((B_r (castV v) : ℚ) / (D_r : ℚ)) +
              G_prev.valPoly (posPrev (castV v))) := fun v => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hVertPrev (castV v)
        refine ⟨h1, h2, h3, h4, ?_⟩
        have htr : ∀ (s1 s2 : Fin (L + 1)) (hs : s1 = s2)
            (v1 : Fin (A.layerWidth s1)) (v2 : Fin (A.layerWidth s2)),
            v1.val = v2.val → A.layerEval s1 v1 = A.layerEval s2 v2 := by
          intro s1 s2 hs; subst hs; intro v1 v2 hv; rw [Fin.ext hv]
        rw [htr t_cur.succ ⟨L - r, by omega⟩ ht_succ v (castV v) rfl]
        exact h5
      have hOneVertex : ∀ (G : AcyclicPMC m) (φ : Fin (G_prev.numAux + 2) → Fin (G.numAux + 2)),
          Preserves G φ → G.entryBound ≤ B_bound → 6 ≤ G.entryBound →
          ∀ u : Fin (A.layerWidth t_cur.castSucc),
            ∃ (G' : AcyclicPMC m) (φ' : Fin (G_prev.numAux + 2) → Fin (G'.numAux + 2))
              (Bu : ℤ) (pIdx nIdx : Fin (G'.numAux + 2)),
              Preserves G' φ' ∧ G'.entryBound ≤ B_bound ∧ 6 ≤ G'.entryBound ∧
              G'.numAux ≤ G.numAux + (4 * s * w + 2) ∧
              (∀ y : Fin (G.numAux + 2), ∃ y' : Fin (G'.numAux + 2),
                G'.valPoly y' = G.valPoly y ∧
                (y ≠ ⟨G.numAux, by omega⟩ → y' ≠ ⟨G'.numAux, by omega⟩) ∧
                (y ≠ ⟨G.numAux + 1, by omega⟩ → y' ≠ ⟨G'.numAux + 1, by omega⟩)) ∧
              Bu.natAbs ≤ D_next ∧
              pIdx = 0 ∧
              pIdx ≠ ⟨G'.numAux, by omega⟩ ∧
              nIdx ≠ ⟨G'.numAux + 1, by omega⟩ ∧
              G'.valPoly nIdx = 1 - G'.valPoly pIdx ∧
              A.layerEval t_cur.castSucc u =
                C (N_next : ℚ) * (C ((Bu : ℚ) / (D_next : ℚ)) + G'.valPoly pIdx) := by
        intro G φ hPres hGB hG6 u
        have hL1_le_Kt : 8 * L1_u u ≤ K_t := by
          dsimp only [K_t]
          have : L1_u u ≤ ∑ u' : Fin (A.layerWidth t_cur.castSucc), L1_u u' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          omega
        exact abp_build_one_vertex A t_cur G_prev G φ E N_r D_r K_t B_bound w s u (cInt u)
          (fun v => B_r (castV v)) (fun v => posPrev (castV v)) (fun v => negPrev (castV v))
          hPres hGB hG6 hE_pos hD_pos hD4 hKt_pos (A.layerWidth_le_width t_cur.succ)
          (fun v => A.support_card_le_maxEdgeSupport t_cur u v) hL1_le_Kt hBD_next
          (by dsimp only [B_bound]; omega) hVertCast (hcInt_eq u)
      -- Apply `hOneVertex` across all `u : Fin (A.layerWidth t_cur.castSucc)`.
      let G_base : AcyclicPMC m := { G_prev with
        entryBound := max G_prev.entryBound 6
        hbound := fun i j => (G_prev.hbound i j).trans (le_max_left _ _) }
      have hGbase_B : G_base.entryBound ≤ B_bound :=
        max_le (hB_prev.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_right stepBits (Nat.le_succ (r + 1))) 6)) (Nat.le_add_left 6 _)
      have hGbase_6 : 6 ≤ G_base.entryBound := le_max_right _ _
      have hAllU : ∀ k : ℕ, k ≤ A.layerWidth t_cur.castSucc →
          ∃ (G : AcyclicPMC m) (φ : Fin (G_prev.numAux + 2) → Fin (G.numAux + 2))
            (Bu_f : ∀ u : Fin (A.layerWidth t_cur.castSucc), u.val < k → ℤ)
            (pF nF : ∀ u : Fin (A.layerWidth t_cur.castSucc), u.val < k → Fin (G.numAux + 2)),
            Preserves G φ ∧ G.entryBound ≤ B_bound ∧ 6 ≤ G.entryBound ∧
            G.numAux ≤ G_prev.numAux + (4 * s * w + 2) * k ∧
            (∀ u : Fin (A.layerWidth t_cur.castSucc), ∀ hu : u.val < k,
              u.val + 1 = k → pF u hu = 0) ∧
            ∀ (u : Fin (A.layerWidth t_cur.castSucc)) (hu : u.val < k),
              (Bu_f u hu).natAbs ≤ D_next ∧
              pF u hu ≠ ⟨G.numAux, by omega⟩ ∧
              nF u hu ≠ ⟨G.numAux + 1, by omega⟩ ∧
              G.valPoly (nF u hu) = 1 - G.valPoly (pF u hu) ∧
              A.layerEval t_cur.castSucc u =
                C (N_next : ℚ) * (C ((Bu_f u hu : ℚ) / (D_next : ℚ)) + G.valPoly (pF u hu)) := by
        intro k hk
        induction k with
        | zero =>
          exact ⟨G_base, id, fun _ hu => absurd hu (Nat.not_lt_zero _),
            fun _ hu => absurd hu (Nat.not_lt_zero _), fun _ hu => absurd hu (Nat.not_lt_zero _),
            ⟨fun _ => rfl, fun _ h => h, fun _ h => h⟩, hGbase_B, hGbase_6, by simp [G_base],
            fun _ hu => absurd hu (Nat.not_lt_zero _), fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
        | succ k ihk =>
          obtain ⟨G, φ, Bu_f, pF, nF, hPres, hGB, hG6, hnum, -, hDone⟩ := ihk (by omega)
          let u₀ : Fin (A.layerWidth t_cur.castSucc) := ⟨k, hk⟩
          obtain ⟨G', φ', Bu₀, pIdx₀, nIdx₀, hPres', hGB', hG6', hnum', hLift, hBu₀_le, hp₀_zero,
            hp₀_ne, hn₀_ne, hdual₀, heval₀⟩ := hOneVertex G φ hPres hGB hG6 u₀
          choose lift hlift_v hlift_s hlift_t using hLift
          refine ⟨G', φ',
            fun u hu => if hlt : u.val < k then Bu_f u hlt else Bu₀,
            fun u hu => if hlt : u.val < k then lift (pF u hlt) else pIdx₀,
            fun u hu => if hlt : u.val < k then lift (nF u hlt) else nIdx₀,
            hPres', hGB', hG6', by rw [Nat.mul_succ]; omega,
            fun u hu hlast => by
              have hnot : ¬ (u.val < k) := by omega
              simp only [hnot, dite_false, hp₀_zero],
            fun u hu => ?_⟩
          by_cases hlt : u.val < k
          · simp only [hlt, dite_true]
            obtain ⟨h1, h2, h3, h4, h5⟩ := hDone u hlt
            refine ⟨h1, hlift_s _ h2, hlift_t _ h3, ?_, ?_⟩
            · rw [hlift_v, hlift_v, h4]
            · rw [hlift_v]; exact h5
          · have hueq : u = u₀ := Fin.ext (by dsimp only [u₀]; omega)
            simp only [hlt, dite_false]
            subst hueq
            exact ⟨hBu₀_le, hp₀_ne, hn₀_ne, hdual₀, heval₀⟩
      obtain ⟨G_fin, φ_fin, Bu_f, pF, nF, -, hGB_fin, -, hnum_fin, hLast_fin, hDone_fin⟩ :=
        hAllU (A.layerWidth t_cur.castSucc) le_rfl
      have hlayer_split :
          (∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) => L - (r + 1) ≤ k.val), A.layerWidth k) =
          A.layerWidth t_cur.castSucc +
            ∑ k ∈ Finset.univ.filter (fun k : Fin (L + 1) => L - r ≤ k.val), A.layerWidth k := by
        have hfilt : Finset.univ.filter (fun k : Fin (L + 1) => L - (r + 1) ≤ k.val) =
            insert t_cur.castSucc (Finset.univ.filter (fun k : Fin (L + 1) => L - r ≤ k.val)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_castSucc, t_cur]; omega
        have hnotmem : t_cur.castSucc ∉
            Finset.univ.filter (fun k : Fin (L + 1) => L - r ≤ k.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, t_cur]; omega
        rw [hfilt, Finset.sum_insert hnotmem]
      let castU (u : Fin (A.layerWidth ⟨L - (r + 1), by omega⟩)) :
          Fin (A.layerWidth t_cur.castSucc) := ⟨u.val, by rw [ht_cast]; exact u.isLt⟩
      refine ⟨G_fin, N_next, D_next,
        fun u => Bu_f (castU u) (castU u).isLt,
        fun u => pF (castU u) (castU u).isLt,
        fun u => nF (castU u) (castU u).isLt,
        hNnext_pos, hDnext_pos, hDnext_4, ?_, hNnext_le, hDnext_le, hGB_fin,
        fun u hu => hLast_fin (castU u) (castU u).isLt (by simpa [castU, ht_cast] using hu),
        fun u => ?_⟩
      · rw [hlayer_split, mul_add]; omega
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hDone_fin (castU u) (castU u).isLt
        refine ⟨h1, h2, h3, h4, ?_⟩
        have htr : ∀ (s1 s2 : Fin (L + 1)) (hs : s1 = s2)
            (u1 : Fin (A.layerWidth s1)) (u2 : Fin (A.layerWidth s2)),
            u1.val = u2.val → A.layerEval s1 u1 = A.layerEval s2 u2 := by
          intro s1 s2 hs; subst hs; intro u1 u2 hu; rw [Fin.ext hu]
        rw [htr ⟨L - (r + 1), by omega⟩ t_cur.castSucc ht_cast.symm u (castU u) rfl]
        exact h5
  -- Instantiate `hStepInv` at `r = L` (`t = 0`), where `A.layerWidth 0 = 1` and `posIdx source =
  -- 0`.
  obtain ⟨G, N_L, D_L, B_L, posIdx, negIdx, hN_pos, hD_pos, -, hG_num, hN_le, hD_le, hGB,
    hPos0, hVert⟩ := hStepInv L le_rfl
  have h0eq : (⟨L - L, by omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp)
  let src' : Fin (A.layerWidth ⟨L - L, by omega⟩) := ⟨0, by rw [h0eq, A.source_width]; decide⟩
  have hsrc_last : src'.val + 1 = A.layerWidth ⟨L - L, by omega⟩ := by
    dsimp only [src']; rw [h0eq, A.source_width]
  have hpos_zero : posIdx src' = 0 := hPos0 src' hsrc_last
  obtain ⟨hB_le, -, -, -, hEval_src⟩ := hVert src'
  rw [hpos_zero] at hEval_src
  have hEval_A : A.eval =
      C (N_L : ℚ) * (C ((B_L src' : ℚ) / (D_L : ℚ)) + G.valPoly 0) := by
    have htr : ∀ (s1 s2 : Fin (L + 1)) (hs : s1 = s2)
        (u1 : Fin (A.layerWidth s1)) (u2 : Fin (A.layerWidth s2)),
        u1.val = u2.val → A.layerEval s1 u1 = A.layerEval s2 u2 := by
      intro s1 s2 hs; subst hs; intro u1 u2 hu; rw [Fin.ext hu]
    rw [ABP.eval_eq_layerEval, htr 0 ⟨L - L, by omega⟩ h0eq.symm A.source src' rfl]
    exact hEval_src
  let β : ℚ := (N_L : ℚ) * ((B_L src' : ℚ) / (D_L : ℚ))
  have hβ_eq : A.eval = C β + C (N_L : ℚ) * G.toPMC.valueNum 0 := by
    rw [hEval_A, mul_add, ← map_mul, G.toPMC_valueNum 0]
  have hβ_divInt : β = Rat.divInt ((N_L : ℤ) * B_L src') (D_L : ℤ) := by
    dsimp only [β]
    rw [Rat.divInt_eq_div]; push_cast; ring
  have hDne : (D_L : ℚ) ≠ 0 := by exact_mod_cast (show D_L ≠ 0 by omega)
  have hβ_den_le : β.den ≤ D_L := by
    have hdvd : (β.den : ℤ) ∣ (D_L : ℤ) := by rw [hβ_divInt]; exact Rat.den_dvd _ _
    exact Nat.le_of_dvd hD_pos (Int.ofNat_dvd.mp hdvd)
  have hβ_num_le : β.num.natAbs ≤ N_L * D_L := by
    have h1 : β * (D_L : ℚ) = ((N_L : ℤ) * B_L src' : ℚ) := by
      dsimp only [β]; push_cast; field_simp [hDne]
    have hqden : (β.den : ℚ) ≠ 0 := by exact_mod_cast β.den_nz
    have h2 : (β.num : ℚ) / (β.den : ℚ) * (D_L : ℚ) = ((N_L : ℤ) * B_L src' : ℚ) := by
      rwa [Rat.num_div_den]
    have h3 : (β.num : ℚ) * (D_L : ℚ) = ((N_L : ℤ) * B_L src' : ℚ) * (β.den : ℚ) := by
      field_simp [hqden] at h2; linarith
    have h4 : β.num * (D_L : ℤ) = (N_L : ℤ) * B_L src' * (β.den : ℤ) := by exact_mod_cast h3
    have h5 := congrArg Int.natAbs h4
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h5
    have h6 : β.num.natAbs * D_L ≤ (N_L * D_L) * D_L := by
      rw [h5]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left N_L hB_le) hβ_den_le
    exact Nat.le_of_mul_le_mul_right h6 hD_pos
  have hfilt_univ : Finset.univ.filter (fun k : Fin (L + 1) => L - L ≤ k.val) = Finset.univ := by
    ext k; simp
  rw [hfilt_univ] at hG_num
  have hbits_ge : (2 * L + 1) * stepBits + 6 ≤ bits := by
    have hsb : stepBits = 6 * ((w + 1) ^ 2 * (s + 1) * (R + 2)) + 12 := by
      dsimp only [stepBits]; ring
    set X := (w + 1) ^ 2 * (s + 1) * (R + 2)
    rw [hsb]
    change (2 * L + 1) * (6 * X + 12) + 6 ≤ 20 * (L + 1) * (X + 2)
    have h1 : (2 * L + 1) * (6 * X + 12) + 6 = 12 * (L * X) + 24 * L + 6 * X + 18 := by ring
    have h2 : 20 * (L + 1) * (X + 2) = 20 * (L * X) + 40 * L + 20 * X + 40 := by ring
    omega
  have hL_step_le : L * stepBits ≤ (2 * L + 1) * stepBits :=
    Nat.mul_le_mul_right stepBits (by omega)
  have hL1_step_le : (L + 1) * stepBits ≤ (2 * L + 1) * stepBits :=
    Nat.mul_le_mul_right stepBits (by omega)
  have hbit_pow : ∀ (x e : ℕ), x ≤ 2 ^ e → bitLen x ≤ e + 1 := fun x e hx => by
    rw [bitLen_eq_log_add_one]
    have h1 : Nat.log 2 x ≤ e := (Nat.log_mono_right hx).trans (by rw [Nat.log_pow (by decide)])
    omega
  refine ⟨N_L, β, G.numAux + 2, G.toPMC, hN_pos, G.toPMC_isSimple, G.toPMC_isWellFormed,
    G.toPMC_valueDen, hβ_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hvf : G.toPMC.valueFunction ⟨0, by omega⟩ v = evalReal (G.valPoly 0) v :=
      G.toPMC_valueFunction (0 : Fin (G.numAux + 2)) v
    rw [hβ_eq, evalReal_add, evalReal_C, evalReal_mul, evalReal_C, G.toPMC_valueNum 0, hvf,
      Rat.cast_natCast]
  · have hsize : ∑ k : Fin (L + 1), A.layerWidth k = A.size := rfl
    rw [hsize] at hG_num; omega
  · exact (hbit_pow N_L (L * stepBits) hN_le).trans (by omega)
  · have hexp : L * stepBits + (L + 1) * stepBits = (2 * L + 1) * stepBits := by
      rw [← add_mul, two_mul, add_assoc]
    have hND : N_L * D_L ≤ 2 ^ ((2 * L + 1) * stepBits) := by
      calc N_L * D_L ≤ 2 ^ (L * stepBits) * 2 ^ ((L + 1) * stepBits) := Nat.mul_le_mul hN_le hD_le
        _ = 2 ^ ((2 * L + 1) * stepBits) := by rw [← pow_add, hexp]
    exact (hbit_pow β.num.natAbs ((2 * L + 1) * stepBits) (hβ_num_le.trans hND)).trans (by omega)
  · exact (hbit_pow β.den ((L + 1) * stepBits) (hβ_den_le.trans hD_le)).trans (by omega)
  · intro i j
    change polyRepSize (G.P i j) ≤ bits
    exact (G.hbound i j).trans (hGB.trans (by omega))

end Papers.arxiv_2504_17020
