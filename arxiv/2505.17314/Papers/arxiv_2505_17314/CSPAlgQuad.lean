module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadBounds

import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.3(2): `O(n^{ω(⌊k/3⌋, ⌈k/3⌉, ⌈(k-1)/3⌉) + ε})` Word-RAM Algorithm for Arity-`≤ 2` CSPs

Certifies `quadMaxCSPProg` (`CSPAlgQuadStep`) for `maxCSP_k(F)` and `minCSP_k(F)` on duplicate-free
constraint sets (`CSPSetInstance F`) with `familyMaxArity F ≤ 2` and `3 ≤ k` (`Theorem 4.3(2)`,
`article.tex:174, 480, 895–943`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma qd {p : Prop}
    (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma quadCrossEdgeInd_congr_mem {F : ConstraintFamily} (Φ : CSPInstance F)
    (P oddStart ar as : ℕ) (har : 1 ≤ ar) (has : 1 ≤ as)
    {m₁ m₂ : ℕ → ℕ} {offC1 offV1 offC2 offV2 wT uR uS : ℕ}
    (h1 : m₁ (oddStart + 2 * (offC1 + uR)) = m₂ (oddStart + 2 * (offC1 + uR)))
    (h2 : m₁ (oddStart + 2 * (offV1 + uR)) = m₂ (oddStart + 2 * (offV1 + uR)))
    (h3 : m₁ (oddStart + 2 * (offC2 + uS)) = m₂ (oddStart + 2 * (offC2 + uS)))
    (h4 : m₁ (oddStart + 2 * (offV2 + uS)) = m₂ (oddStart + 2 * (offV2 + uS))) :
    quadCrossEdgeInd Φ P ar as har has
      (fun v ↦ m₁ (oddStart + 2 * (offC1 + v))) (fun v ↦ m₁ (oddStart + 2 * (offV1 + v)))
      (fun v ↦ m₁ (oddStart + 2 * (offC2 + v))) (fun v ↦ m₁ (oddStart + 2 * (offV2 + v)))
      wT uR uS =
    quadCrossEdgeInd Φ P ar as har has
      (fun v ↦ m₂ (oddStart + 2 * (offC1 + v))) (fun v ↦ m₂ (oddStart + 2 * (offV1 + v)))
      (fun v ↦ m₂ (oddStart + 2 * (offC2 + v))) (fun v ↦ m₂ (oddStart + 2 * (offV2 + v)))
      wT uR uS := by
  let Q (m : ℕ → ℕ) : Prop :=
    m (oddStart + 2 * (offV1 + uR)) = 1 ∧ m (oddStart + 2 * (offV2 + uS)) = 1 ∧
    ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (m (oddStart + 2 * (offC1 + uR))) i < Φ.n)
      (hS : ∀ j : Fin as, decodeBaseVec P as (m (oddStart + 2 * (offC2 + uS))) j < Φ.n),
      let tr := fun i ↦ ⟨decodeBaseVec P ar (m (oddStart + 2 * (offC1 + uR))) i, hR i⟩
      let ts := fun j ↦ ⟨decodeBaseVec P as (m (oddStart + 2 * (offC2 + uS))) j, hS j⟩
      tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧ quadCrossWeight Φ tr ts = wT
  have hiff : Q m₁ ↔ Q m₂ := by dsimp only [Q]; rw [h1, h2, h3, h4]
  rw [quadCrossEdgeInd_eq_ite, quadCrossEdgeInd_eq_ite]
  by_cases hP : Q m₁
  · rw [ite_eq_left (classical_decide_eq_true hP),
      ite_eq_left (classical_decide_eq_true (hiff.mp hP))]
  · rw [ite_eq_right (by rw [classical_decide_eq_false hP]; decide),
      ite_eq_right (by rw [classical_decide_eq_false (mt hiff.mpr hP)]; decide)]

private lemma quadChildMat_congr {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) {m₁ m₂ : ℕ → ℕ}
    (hstat : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      m₁ (oddStart + 2 * s) = m₂ (oddStart + 2 * s))
    (box : Box3) (sNext w12 w23 : ℕ)
    (hcb1 : (box.1 + 1) * sNext ^ quadA1 k ≤ P ^ quadA1 k)
    (hcb2 : (box.2.1 + 1) * sNext ^ quadA2 k ≤ P ^ quadA2 k)
    (hcb3 : (box.2.2 + 1) * sNext ^ quadA3 k ≤ P ^ quadA3 k) :
    quadChildMat Φ P k oddStart hk m₁ box sNext w12 w23 =
      quadChildMat Φ P k oddStart hk m₂ box sNext w12 w23 := by
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  rw [quadChildMat_eq, quadChildMat_eq]
  dsimp only
  congr 1
  · funext i l; split_ifs with h1 _
    · have hi : box.1 * sNext ^ quadA1 k + i.val < P ^ quadA1 k := by
        rw [Nat.add_mul, Nat.one_mul] at hcb1; omega
      have hl : box.2.1 * sNext ^ quadA2 k + l.val < P ^ quadA2 k := by
        rw [Nat.add_mul, Nat.one_mul] at hcb2; omega
      have hs := fun s (h : s < sl.prev1) ↦ hstat s h
      exact quadCrossEdgeInd_congr_mem Φ P oddStart _ _ _ _
        (hs _ (by simp [sl]; omega))
        (hs _ (by simp [sl]; omega))
        (hs _ (by simp [sl]; omega))
        (hs _ (by simp [sl]; omega))
    · rfl
    · rfl
  · funext l j; split_ifs with h1 _
    · have hl : box.2.1 * sNext ^ quadA2 k + l.val < P ^ quadA2 k := by
        rw [Nat.add_mul, Nat.one_mul] at hcb2; omega
      have hj : box.2.2 * sNext ^ quadA3 k + j.val < P ^ quadA3 k := by
        rw [Nat.add_mul, Nat.one_mul] at hcb3; omega
      have hs := fun s (h : s < sl.prev1) ↦ hstat s h
      exact quadCrossEdgeInd_congr_mem Φ P oddStart _ _ _ _
        (hs _ (by simp [sl]; omega))
        (hs _ (by simp [sl]; omega))
        (hs _ (by simp [sl]; omega))
        (hs _ (by simp [sl]; omega))
    · rfl
    · rfl

private lemma quad_call_step {F : ConstraintFamily} {k w D P oddStart r_mm kW_mm : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (sub : Program .standard r_mm) (time_mm : RectMatMulInstance → ℕ → ℕ)
    (hP_eq : P = 2 ^ D) (hoddStart : oddStart % 2 = 1) (hw1 : 1 ≤ w) (hf2 : Fits w 2)
    (hstat0 : QuadStaticTables x.inst D P k oddStart mem0)
    (hstatic_fits0 : ∀ s < (mkQuadSlots x.inst.n x.inst.constraints.length P k).prev1,
      Fits w (mem0 (oddStart + 2 * s)))
    (hsub_comp : sub.ComputesListInTime (fun _ ↦ encodeRectMatMul) time_mm
      (fun M w ↦ logWidth kW_mm M.scale ≤ w) rectMatMulOutput)
    (st : QuadSim) (hinv_st : QuadSimInv x D P k oddStart hk mem0 st) (hct : st.ctrl.cont = 1)
    (hinv_next : QuadSimInv x D P k oddStart hk mem0
      (quadSimStep x.inst D P k oddStart hk mem0 st))
    (hsub_w :
      let child := quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx
      let mat := quadChildMat x.inst P k oddStart hk mem0 child st.ctrl.sNext
        st.ctrl.w12 st.ctrl.w23
      logWidth kW_mm mat.scale ≤ w - 1 ∧ InputFits (w - 1) (encodeRectMatMul mat))
    (hfit_iter_all : Fits w (oddStart +
      2 * (mkQuadSlots x.inst.n x.inst.constraints.length P k).totalSlots +
      4 * (x.inst.n + 1) ^ 2 + 16 * x.inst.constraints.length +
      2 * quadNodeShift x.inst.constraints.length (quadA1 k) +
      2 * quadNodeShift x.inst.constraints.length (quadA2 k) +
      2 * quadNodeShift x.inst.constraints.length (quadA3 k) +
      32 * k * k * F.length + 16 * k * k * x.inst.constraints.length +
      quadW12Max F k + quadW23Max F k + quadW13Max F k +
      10 * P ^ k + 3 * P + D + 2 ^ k + 100))
    (z : Data (r_mm + 8 + quadBankSize F k))
    (hclean : CleanOuterState (r := r_mm) (R := r_mm + 8 + quadBankSize F k) (by omega)
      (oddStart + 2 * (mkQuadSlots x.inst.n x.inst.constraints.length P k).totalSlots) z)
    (hmatch : QuadMachineMatch x.inst D P k oddStart r_mm mem0 st z) :
    let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
    let oddLogBase := oddStart + 2 * sl.totalSlots
    let R_big := r_mm + 8 + quadBankSize F k
    let child := quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx
    let mat := quadChildMat x.inst P k oddStart hk mem0 child st.ctrl.sNext
      st.ctrl.w12 st.ctrl.w23
    let C_in := 12 * k * k + 2 * k + 65
    let T_prep := (12 * k * k + 2 * k + 90) *
      ((st.ctrl.sNext ^ quadA1 k + 1) * (st.ctrl.sNext ^ quadA2 k + 1) +
       (st.ctrl.sNext ^ quadA2 k + 1) * (st.ctrl.sNext ^ quadA3 k + 1)) + 2 * k + 120
    let T_post := 1 + ((st.ctrl.sNext ^ quadA1 k *
      (st.ctrl.sNext ^ quadA3 k * C_in + 2 * k + 30) + 10) + 75 +
      (42 * quadSimCommitCost x.inst D P k oddStart hk mem0 st + 55))
    ∃ (subInp : List ℕ) (x_prep : Data R_big),
      subInp.length ≤ (encodeRectMatMul mat).length ∧
      InputFits (w - 1) subInp ∧
      ExecWithin w (quadPrepCall F k hk r_mm) z x_prep T_prep ∧
      (∀ a : ℕ, x_prep.mem (2 * a) = (Data.init subInp : Data r_mm).mem a) ∧
      (∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → x_prep.mem (2 * b + 1) = 0) ∧
      x_prep.regs ⟨r_mm + 6, by omega⟩ = oddLogBase ∧
      ∃ (t_s : State r_mm) (m_s subVal : ℕ),
        m_s ≤ time_mm mat (w - 1) ∧
        Runs (w - 1) sub (.init subInp) t_s m_s ∧
        step (w - 1) sub t_s = .halt subVal ∧
        ∀ (y_sub : Data R_big),
          y_sub.regs ⟨r_mm + 4, by omega⟩ = subVal →
          (∀ a : ℕ, y_sub.mem (2 * a) = t_s.data.mem a) →
          (∀ b : ℕ, 2 * b + 1 < oddLogBase → y_sub.mem (2 * b + 1) = x_prep.mem (2 * b + 1)) →
          y_sub.regs ⟨r_mm + 5, by omega⟩ = subInp.length →
          y_sub.regs ⟨r_mm + 6, by omega⟩ = oddLogBase →
          (∀ q : Fin R_big, r_mm + 8 ≤ q.val → y_sub.regs q = x_prep.regs q) →
          ∃ y_post : Data R_big,
            ExecWithin w (quadPostCall F k hk r_mm) y_sub y_post T_post ∧
            (∀ a : ℕ, y_post.mem (2 * a) = y_sub.mem (2 * a)) ∧
            (∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → y_post.mem (2 * b + 1) = y_sub.mem (2 * b + 1)) ∧
            y_post.regs ⟨r_mm + 3, by omega⟩ = y_sub.regs ⟨r_mm + 3, by omega⟩ ∧
            y_post.regs ⟨r_mm + 5, by omega⟩ = y_sub.regs ⟨r_mm + 5, by omega⟩ ∧
            y_post.regs ⟨r_mm + 6, by omega⟩ = oddLogBase ∧
            (∀ z_clean : Data R_big,
              CleanOuterState (r := r_mm) (R := R_big) (by omega) oddLogBase z_clean →
              (∀ b : ℕ, 2 * b + 1 < oddLogBase →
                z_clean.mem (2 * b + 1) = y_post.mem (2 * b + 1)) →
              (∀ q : Fin R_big, r_mm + 6 ≤ q.val → z_clean.regs q = y_post.regs q) →
              QuadMachineMatch x.inst D P k oddStart r_mm mem0
                (quadSimStep x.inst D P k oddStart hk mem0 st) z_clean) := by
  intro sl oddLogBase R_big child mat C_in T_prep T_post
  let fB := quadStepBank F k r_mm
  have hfB_inj : fB.Injective := quadStepBank_injective F k r_mm
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  obtain ⟨hcurD, hsn_eq, hpl1, hlen_prev, hbi_lt, hci_lt, hal_eq,
    hw12, hw23, hw13, hleaf0, hprev_grid, _, _, _, hact_lt, hdiag_iff, hdiag_sound, _⟩ :=
    hinv_st.active_inv hct
  have hsNext_pos : 1 ≤ st.ctrl.sNext := by rw [hsn_eq]; exact Nat.one_le_two_pow
  have hsNext_le : 2 * st.ctrl.sNext ≤ P := by
    rw [hsn_eq, hP_eq, show 2 * 2 ^ (D - 1 - st.ctrl.curD) = 2 ^ (D - st.ctrl.curD) from by
      rw [← pow_succ', show D - 1 - st.ctrl.curD + 1 = D - st.ctrl.curD from by omega]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpl_le_Dcap : st.ctrl.prevLen ≤ D_cap := by
    have h1 := prevLen_le_grid_diags hinv_st hct
    have hmd : 2 ^ st.ctrl.curD ≤ P := by
      rw [hP_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h23 : (2 ^ st.ctrl.curD) ^ (quadA2 k + quadA3 k) ≤ N2 * N3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    have h13 : (2 ^ st.ctrl.curD) ^ (quadA1 k + quadA3 k) ≤ N1 * N3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    have h12 : (2 ^ st.ctrl.curD) ^ (quadA1 k + quadA2 k) ≤ N1 * N2 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    dsimp [D_cap]; omega
  let parent := st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)
  have hbi_prev : st.ctrl.bIdx < st.prevBoxes.length := by omega
  have hpar_eq : parent = st.prevBoxes[st.ctrl.bIdx]'hbi_prev := by
    dsimp [parent]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi_prev]; rfl
  have hpar_mem : parent ∈ st.prevBoxes := by rw [hpar_eq]; exact List.getElem_mem hbi_prev
  have hpar_bd : (parent.1 + 1) * (2 * st.ctrl.sNext) ^ quadA1 k ≤ N1 ∧
      (parent.2.1 + 1) * (2 * st.ctrl.sNext) ^ quadA2 k ≤ N2 ∧
      (parent.2.2 + 1) * (2 * st.ctrl.sNext) ^ quadA3 k ≤ N3 := by
    obtain ⟨hp1, hp2, hp3⟩ := hprev_grid parent hpar_mem
    have hms : 2 ^ st.ctrl.curD * (2 * st.ctrl.sNext) = P := by
      rw [hsn_eq, hP_eq, show 2 * 2 ^ (D - 1 - st.ctrl.curD) = 2 ^ (D - st.ctrl.curD) from by
        rw [← pow_succ', show D - 1 - st.ctrl.curD + 1 = D - st.ctrl.curD from by omega],
        ← pow_add, show st.ctrl.curD + (D - st.ctrl.curD) = D from by omega]
    have h1 : ∀ a, ∀ u < (2 ^ st.ctrl.curD) ^ a, (u + 1) * (2 * st.ctrl.sNext) ^ a ≤ P ^ a :=
      fun a u hu ↦ by
        calc (u + 1) * (2 * st.ctrl.sNext) ^ a
            ≤ (2 ^ st.ctrl.curD) ^ a * (2 * st.ctrl.sNext) ^ a :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
          _ = (2 ^ st.ctrl.curD * (2 * st.ctrl.sNext)) ^ a := (Nat.mul_pow _ _ _).symm
          _ = P ^ a := by rw [hms]
    exact ⟨h1 _ _ hp1, h1 _ _ hp2, h1 _ _ hp3⟩
  have hprev_bi := hmatch.prev_agree hct st.ctrl.bIdx hbi_prev
  rw [← hpar_eq] at hprev_bi
  have hzb_stat : QuadStaticTables x.inst D P k oddStart (z.comap fB).mem :=
    hstat0.of_mem_agree hmatch.static_agree
  have hzb_sfit : ∀ s < sl.prev1, Fits w ((z.comap fB).mem (oddStart + 2 * s)) := fun s hs ↦ by
    change Fits w (z.mem (oddStart + 2 * s)); rw [hmatch.static_agree s hs]
    exact hstatic_fits0 s hs
  obtain ⟨x_ps, ex_ps, hxps_even, hxps_odd, hxps_i1, hxps_i2, hxps_i3, hxps_dp, hxps_dq,
    hxps_dr, hcb1, hcb2, hcb3, hxps_lt26⟩ :=
    exec_quadPrepCall0 (w := w) (r_mm := r_mm) hk har x.inst (z.comap fB) hzb_stat hzb_sfit
      hclean.even_zero st.ctrl.sNext st.ctrl.bIdx st.ctrl.cIdx st.ctrl.w12 st.ctrl.w23
      parent hsNext_pos hsNext_le (show st.ctrl.bIdx < D_cap by omega) hci_lt hpar_bd
      hmatch.r_n hmatch.r_os hmatch.r_p hmatch.ctrl_eq.2.2.1 hmatch.ctrl_eq.2.2.2.1
      hmatch.ctrl_eq.2.2.2.2.1 hmatch.ctrl_eq.2.2.2.2.2.2.2.1 hmatch.ctrl_eq.2.2.2.2.2.2.2.2.1
      hmatch.r_n1 hmatch.r_n2 hmatch.r_n3 hmatch.r_dc hmatch.r_1 hmatch.r_0
      (congrArg Prod.fst hprev_bi) (congrArg (fun q : Box3 ↦ q.2.1) hprev_bi)
      (congrArg (fun q : Box3 ↦ q.2.2) hprev_bi) (hfit_iter_all.of_le (by omega))
  have hmat_eq : quadChildMat x.inst P k oddStart hk (z.comap fB).mem
      (quadChildBoxOf k parent st.ctrl.cIdx) st.ctrl.sNext st.ctrl.w12 st.ctrl.w23 = mat :=
    quadChildMat_congr x.inst P k oddStart hk hmatch.static_agree
      (quadChildBoxOf k parent st.ctrl.cIdx) st.ctrl.sNext st.ctrl.w12 st.ctrl.w23 hcb1 hcb2 hcb3
  rw [hmat_eq] at hxps_even
  let x_prep : Data R_big := x_ps.extend fB z
  have ex_prep : ExecWithin w (quadPrepCall F k hk r_mm) z x_prep T_prep := by
    simpa only [quadPrepCall_eq, T_prep] using ex_ps.rename hfB_inj
  obtain ⟨n_s, ⟨t_s, m_s, subVal, hruns_s, hhalt_s, hout_s, hfit_out_s, rfl⟩, hn_s_le⟩ :=
    hsub_comp mat (w - 1) hsub_w.1 hsub_w.2
  refine ⟨encodeRectMatMul mat, x_prep, le_rfl, hsub_w.2, ex_prep,
    by intro a; rw [Data.extend_mem]; exact hxps_even a,
    by intro b hb; rw [Data.extend_mem, hxps_odd b]; exact hclean.odd_zero b hb,
    by rw [Data.extend_regs_of_eq hfB_inj x_ps z (qR 1) ⟨r_mm + 6, by omega⟩ rfl,
         hxps_lt26 (qR 1) qd, Data.comap_regs]
       exact hclean.reg_oddBase,
    t_s, m_s, subVal, Nat.le_of_succ_le hn_s_le, hruns_s, hhalt_s, ?_⟩
  intro y_sub hys_4 hys_even hys_odd_lt hys_5 hys_6 hys_ge8
  let y_sub1 := y_sub.set ⟨r_mm + 7, by omega⟩ 1
  have e_c1 : ExecWithin (B := .standard) w (.op (.const ⟨r_mm + 7, by omega⟩ 1))
      y_sub y_sub1 1 := ExecWithin.const (hf2.of_le (by decide))
  let u0 : Data (quadBankSize F k) := y_sub1.comap fB
  have hu0_mem : u0.mem = y_sub.mem := rfl
  have hu0_odd_s : ∀ s < sl.totalSlots, u0.mem (oddStart + 2 * s) = z.mem (oddStart + 2 * s) :=
    fun s hs ↦ by
      have h1 := hys_odd_lt ((oddStart + 2 * s) / 2) (by dsimp [oddLogBase]; omega)
      rw [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at h1
      have h2 := hxps_odd ((oddStart + 2 * s) / 2)
      rw [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at h2
      exact h1.trans ((congrFun (Data.extend_mem fB x_ps z) _).trans h2)
  have hu0_reg_ge3 : ∀ j : Fin (quadBankSize F k), 3 ≤ j.val → u0.regs j = x_ps.regs j :=
    fun j hj ↦ by
      have hge8 : r_mm + 8 ≤ (fB j).val := quadBank_ge8 F k r_mm j hj
      have hne7 : fB j ≠ ⟨r_mm + 7, by omega⟩ := fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; omega
      change y_sub1.regs (fB j) = x_ps.regs j
      simp only [y_sub1, Data.set_regs, Function.update_of_ne hne7]
      rw [hys_ge8 (fB j) hge8, Data.extend_regs_of_eq hfB_inj x_ps z j (fB j) rfl]
  have hu0_reg_3_25 : ∀ j : Fin (quadBankSize F k), 3 ≤ j.val → j.val < 26 →
      u0.regs j = (z.comap fB).regs j := fun j hj3 hj26 ↦
    (hu0_reg_ge3 j hj3).trans (hxps_lt26 j hj26)
  have hu0_sub : u0.regs (qR 0) = subVal := by
    change y_sub1.regs ⟨r_mm + 4, by omega⟩ = subVal; simp [y_sub1, hys_4]
  have hu0_ob : u0.regs (qR 1) = oddLogBase := by
    change y_sub1.regs ⟨r_mm + 6, by omega⟩ = oddLogBase; simp [y_sub1, hys_6]
  have hu0_cont : u0.regs (qR 2) = 1 := by
    change y_sub1.regs ⟨r_mm + 7, by omega⟩ = 1; simp [y_sub1]
  have hsl_lt : sl.prev1 ≤ sl.totalSlots ∧ sl.prev1 + 12 * D_cap ≤ sl.totalSlots ∧
      sl.prev2 = sl.prev1 + D_cap ∧ sl.prev3 = sl.prev1 + 2 * D_cap ∧
      sl.diagSeen = sl.prev1 + 6 * D_cap ∧ sl.diagShift = sl.prev1 + 7 * D_cap ∧
      sl.diagB1 = sl.prev1 + 8 * D_cap ∧ sl.diagB2 = sl.prev1 + 9 * D_cap ∧
      sl.diagB3 = sl.prev1 + 10 * D_cap ∧ sl.active = sl.prev1 + 11 * D_cap := by
    simp only [sl, mkQuadSlots_prev1, mkQuadSlots_prev2, mkQuadSlots_prev3, mkQuadSlots_diagSeen,
      mkQuadSlots_diagShift, mkQuadSlots_diagB1, mkQuadSlots_diagB2, mkQuadSlots_diagB3,
      mkQuadSlots_active, mkQuadSlots_totalSlots, D_cap, N1, N2, N3]
    exact ⟨by omega, by omega, trivial, trivial, by ring, by ring, by ring, by ring, by ring,
      by ring⟩
  have hmat_u0 : quadChildMat x.inst P k oddStart hk u0.mem child st.ctrl.sNext
      st.ctrl.w12 st.ctrl.w23 = mat :=
    quadChildMat_congr x.inst P k oddStart hk
      (fun s hs ↦ (hu0_odd_s s (lt_of_lt_of_le hs hsl_lt.1)).trans (hmatch.static_agree s hs))
      child st.ctrl.sNext st.ctrl.w12 st.ctrl.w23 hcb1 hcb2 hcb3
  have hprod_u0 :
      let M := quadChildMat x.inst P k oddStart hk u0.mem child st.ctrl.sNext
        st.ctrl.w12 st.ctrl.w23
      let p := st.ctrl.sNext ^ quadA1 k; let r := st.ctrl.sNext ^ quadA3 k
      ∀ (i : ℕ) (hi : i < p) (j : ℕ) (hj : j < r),
        u0.mem (2 * (subVal + 3 + i * (r + 1) + j)) =
          ∑ l : Fin M.q,
            M.matA ⟨i, by simp only [M, quadChildMat_p]; exact Nat.lt_succ_of_lt hi⟩ l *
            M.matB l ⟨j, by simp only [M, quadChildMat_r]; exact Nat.lt_succ_of_lt hj⟩ := by
    intro M p r i hi j hj
    have hidx_lt : 2 + i * (r + 1) + j < (rectMatMulOutput mat).length := by
      rw [length_rectMatMulOutput]
      change 2 + i * (r + 1) + j < 2 + (p + 1) * (r + 1)
      clear * - hi hj; nlinarith
    have hmem_ts : t_s.data.mem (subVal + 3 + i * (r + 1) + j) =
        ∑ l : Fin mat.q,
          mat.matA ⟨i, by simp only [mat, quadChildMat_p]; exact Nat.lt_succ_of_lt hi⟩ l *
          mat.matB l ⟨j, by simp only [mat, quadChildMat_r]; exact Nat.lt_succ_of_lt hj⟩ := by
      have hg := getElem_outputList t_s.data.mem subVal (2 + i * (r + 1) + j)
        (by rw [hout_s]; exact hidx_lt)
      rw [show subVal + 1 + (2 + i * (r + 1) + j) = subVal + 3 + i * (r + 1) + j from by omega]
        at hg
      rw [← hg]
      have hge : (rectMatMulOutput mat)[2 + i * (r + 1) + j]'hidx_lt =
          ∑ l : Fin mat.q,
            mat.matA ⟨i, by simp only [mat, quadChildMat_p]; exact Nat.lt_succ_of_lt hi⟩ l *
            mat.matB l ⟨j, by simp only [mat, quadChildMat_r]; exact Nat.lt_succ_of_lt hj⟩ :=
        getElem_rectMatMulOutput_entry mat
          ⟨i, by simp only [mat, quadChildMat_p]; exact Nat.lt_succ_of_lt hi⟩
          ⟨j, by simp only [mat, quadChildMat_r]; exact Nat.lt_succ_of_lt hj⟩ hidx_lt
      simpa only [hout_s] using hge
    have hsum_congr : ∀ {A B : RectMatMulInstance}, A = B →
        ∀ (hiA : i < A.p) (hjA : j < A.r) (hiB : i < B.p) (hjB : j < B.r),
          ∑ l : Fin A.q, A.matA ⟨i, hiA⟩ l * A.matB l ⟨j, hjA⟩ =
            ∑ l : Fin B.q, B.matA ⟨i, hiB⟩ l * B.matB l ⟨j, hjB⟩ := by
      rintro A _ rfl _ _ _ _; rfl
    rw [hu0_mem, hys_even, hmem_ts]
    exact hsum_congr hmat_u0.symm _ _ _ _
  have hfit_out_u0 : Fits w (2 * (subVal + 3 + st.ctrl.sNext ^ quadA1 k *
      (st.ctrl.sNext ^ quadA3 k + 1) + st.ctrl.sNext ^ quadA3 k)) := by
    refine fits_double_of_fits_sub_one hw1 ?_
    have hlen_eq : (rectMatMulOutput mat).length =
        3 + st.ctrl.sNext ^ quadA1 k * (st.ctrl.sNext ^ quadA3 k + 1) +
          st.ctrl.sNext ^ quadA3 k := by
      rw [length_rectMatMulOutput]
      change 2 + (st.ctrl.sNext ^ quadA1 k + 1) * (st.ctrl.sNext ^ quadA3 k + 1) = _; ring
    rw [hlen_eq] at hfit_out_s; exact hfit_out_s.of_le (by omega)
  have hu0_dinv : QuadDiagTableInv N1 N2 N3 oddStart sl st.ctrl.actLen u0.mem := by
    have hdi := hmatch.diag_inv
    have hal : st.ctrl.actLen ≤ D_cap := hdi.actLen_le
    refine ⟨hdi.actLen_le,
      fun j hj ↦ by rw [hu0_odd_s (sl.active + j) (by omega)]; exact hdi.active_lt j hj,
      fun j₁ hj₁ j₂ hj₂ hEq ↦ by
        rw [hu0_odd_s (sl.active + j₁) (by omega), hu0_odd_s (sl.active + j₂) (by omega)] at hEq
        exact hdi.active_inj j₁ hj₁ j₂ hj₂ hEq,
      fun idx hidx ↦ by
        change idx < D_cap at hidx
        rw [hu0_odd_s (sl.diagSeen + idx) (by omega)]
        refine ⟨⟨fun h1 ↦ ?_, fun ⟨j, hj, hact⟩ ↦ ?_⟩, (hdi.seen_iff idx hidx).2⟩
        · obtain ⟨j, hj, hact⟩ := (hdi.seen_iff idx hidx).1.mp h1
          exact ⟨j, hj, (hu0_odd_s (sl.active + j) (by omega)).trans hact⟩
        · rw [hu0_odd_s (sl.active + j) (by omega)] at hact
          exact (hdi.seen_iff idx hidx).1.mpr ⟨j, hj, hact⟩,
      fun idx hidx h1 ↦ by
        change idx < D_cap at hidx
        rw [hu0_odd_s (sl.diagSeen + idx) (by omega)] at h1
        dsimp only
        rw [hu0_odd_s (sl.diagB1 + idx) (by omega), hu0_odd_s (sl.diagB2 + idx) (by omega),
          hu0_odd_s (sl.diagB3 + idx) (by omega), hu0_odd_s (sl.diagShift + idx) (by omega)]
        exact hdi.entry_sound idx hidx h1⟩
  obtain ⟨u3, eu3, hu3_even, hu3_odd_ge, hu3_ob, hu3_act_le, hu3_match⟩ :=
    exec_quadPostCall0_step (w := w) (r_mm := r_mm) hk har x mem0 hstat0 hstatic_fits0 st
      hinv_st hct u0 subVal
      (fun s hs ↦ (hu0_odd_s s (lt_of_lt_of_le hs hsl_lt.1)).trans (hmatch.static_agree s hs))
      ⟨hu0_cont.trans hct.symm,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.2.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.2.2.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.2.2.2.2.2.1,
       (hu0_reg_3_25 _ qd qd).trans hmatch.ctrl_eq.2.2.2.2.2.2.2.2.2⟩
      hu0_sub hu0_ob ((hu0_reg_3_25 _ qd qd).trans hmatch.best_eq)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_n) ((hu0_reg_3_25 _ qd qd).trans hmatch.r_m)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_os) ((hu0_reg_3_25 _ qd qd).trans hmatch.r_pe)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_ns) ((hu0_reg_3_25 _ qd qd).trans hmatch.r_d)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_p) ((hu0_reg_3_25 _ qd qd).trans hmatch.r_n1)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_n2) ((hu0_reg_3_25 _ qd qd).trans hmatch.r_n3)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_dc) ((hu0_reg_3_25 _ qd qd).trans hmatch.r_1)
      ((hu0_reg_3_25 _ qd qd).trans hmatch.r_0) hu0_dinv
      (fun j hj ↦ by
        have hjD : j < D_cap := by omega
        dsimp only
        rw [hu0_odd_s (sl.prev1 + j) (by omega), hu0_odd_s (sl.prev2 + j) (by omega),
          hu0_odd_s (sl.prev3 + j) (by omega)]
        exact hmatch.prev_agree hct j hj)
      (fun j hj ↦ by
        have hal : st.ctrl.actLen ≤ D_cap := hmatch.diag_inv.actLen_le
        have hjD : j < D_cap := by omega
        dsimp only; rw [hu0_odd_s (sl.active + j) (by omega)]; exact hmatch.act_agree j hj)
      (fun idx hidx ↦ by
        change idx < D_cap at hidx; dsimp only
        rw [hu0_odd_s (sl.diagSeen + idx) (by omega), hu0_odd_s (sl.diagShift + idx) (by omega),
          hu0_odd_s (sl.diagB1 + idx) (by omega), hu0_odd_s (sl.diagB2 + idx) (by omega),
          hu0_odd_s (sl.diagB3 + idx) (by omega)]
        exact hmatch.diag_agree idx hidx)
      ⟨(hu0_reg_ge3 _ qd).trans hxps_i1, (hu0_reg_ge3 _ qd).trans hxps_i2,
       (hu0_reg_ge3 _ qd).trans hxps_i3, (hu0_reg_ge3 _ qd).trans hxps_dp,
       (hu0_reg_ge3 _ qd).trans hxps_dr, hcb1, hcb2, hcb3⟩
      hprod_u0 hfit_out_u0 (hfit_iter_all.of_le (by omega))
  let y_post : Data R_big := u3.extend fB y_sub1
  have e_post : ExecWithin w (quadPostCall F k hk r_mm) y_sub y_post T_post :=
    e_c1.seq (eu3.rename hfB_inj)
  refine ⟨y_post, e_post,
    by intro a; rw [Data.extend_mem]; exact hu3_even a,
    by intro b hb; rw [Data.extend_mem]; exact hu3_odd_ge b hb,
    by rw [Data.extend_regs_of_forall_ne u3 y_sub1 _ (quadBank_ne_r3 F k r_mm)]
       exact Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) 1 _,
    by rw [Data.extend_regs_of_forall_ne u3 y_sub1 _ (quadBank_ne_r5 F k r_mm)]
       exact Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) 1 _,
    by rw [Data.extend_regs_of_eq hfB_inj u3 y_sub1 (qR 1) ⟨r_mm + 6, by omega⟩ rfl]; exact hu3_ob,
    fun z_clean _ hzc_odd hzc_regs ↦ ?_⟩
  have hprev_le1 : (quadSimStep x.inst D P k oddStart hk mem0 st).ctrl.cont = 1 →
      (quadSimStep x.inst D P k oddStart hk mem0 st).prevBoxes.length ≤ D_cap := by
    intro hct1
    have hpl1' := prevLen_le_grid_diags hinv_next hct1
    have hlen1 := (hinv_next.active_inv hct1).2.2.2.1
    have hcd1 := (hinv_next.active_inv hct1).1
    have hmd : 2 ^ (quadSimStep x.inst D P k oddStart hk mem0 st).ctrl.curD ≤ P :=
      (Nat.pow_le_pow_right (by decide) hcd1.le).trans hP_eq.symm.le
    have h23 : (2 ^ (quadSimStep x.inst D P k oddStart hk mem0 st).ctrl.curD) ^
        (quadA2 k + quadA3 k) ≤ N2 * N3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    have h13 : (2 ^ (quadSimStep x.inst D P k oddStart hk mem0 st).ctrl.curD) ^
        (quadA1 k + quadA3 k) ≤ N1 * N3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    have h12 : (2 ^ (quadSimStep x.inst D P k oddStart hk mem0 st).ctrl.curD) ^
        (quadA1 k + quadA2 k) ≤ N1 * N2 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    dsimp [D_cap]; omega
  exact quadMachineMatch_of_clean_agree hoddStart hprev_le1 hu3_act_le (hu3_match y_sub1)
    hzc_odd hzc_regs

/-! ### 4. Main Theorem 4.3(2): `maxCSP_k(F)` and `minCSP_k(F)` for Arity-`≤ 2` Families -/

/-- **Theorem 4.3(2)** (`article.tex:174, 480`, `maxCSP_k(F)`): for any Boolean constraint family
`F` with `familyMaxArity F ≤ 2`, any `3 ≤ k`, and any real exponent
`γ > quadOmega k = ω(⌊k/3⌋, ⌈k/3⌉, ⌈(k-1)/3⌉)`, `maxCSP_k(F)` on duplicate-free constraint sets
is solvable in `O(n^γ)` instructions on `Cslib.WordRAM` (`Basis.standard`). -/
theorem maxCSPSetAtRate_of_familyMaxArity_le_two {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (hγ : quadOmega k < γ) :
    MaxCSPSetAtRate F k γ := by
  let γ₁ : ℝ := min γ ((k + 1 : ℕ) : ℝ)
  have hγ₁_le : γ₁ ≤ γ := min_le_left _ _
  have hγ₁_le_k1 : γ₁ ≤ ((k + 1 : ℕ) : ℝ) := min_le_right _ _
  obtain ⟨h2_le_om, ha12_le, ha23_le, ha13_le, hom_le_k⟩ := quadOmega_bounds hk
  have hom_lt_γ₁ : quadOmega k < γ₁ :=
    lt_min hγ (lt_of_le_of_lt hom_le_k (by exact_mod_cast Nat.lt_succ_self k))
  let γ' : ℝ := (quadOmega k + γ₁) / 2
  have hom_lt_γ' : quadOmega k < γ' := by dsimp [γ']; linarith
  have hγ'_lt_γ₁ : γ' < γ₁ := by dsimp [γ']; linarith
  have h2_le_γ' : (2 : ℝ) ≤ γ' := le_trans h2_le_om hom_lt_γ'.le
  have hγ'_nn : (0 : ℝ) ≤ γ' := by linarith
  have hγ₁_nn : (0 : ℝ) ≤ γ₁ := by linarith
  -- Obtain the rectangular matrix multiplication subroutine `sub` at exponent `γ' > quadOmega k`:
  obtain ⟨kW_mm, r_mm, sub, time_mm, hkW_mm, hsub_comp, hsub_bd⟩ :=
    rectMatMulAtRate_of_lt hom_lt_γ'
  obtain ⟨K_mm, hK_mm, hK_mm_bd⟩ := hsub_bd 2 (by decide)
  -- Fixed word-width multiplier `kW_outer` and asymptotic constant `K_tot`:
  let R_max := familyMaxArity F
  let W := max R_max 2
  let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 24
  let C_p1 := 2 ^ R_max * T_sub + 12 * F.length + 30
  let T_s := 12 * (k + k * k) + 5 * k + 90
  let C_in := 12 * k * k + 2 * k + 65
  let K_init : ℕ := quadKInit F k
  let K_loop : ℕ := quadKLoop F k r_mm K_mm γ' γ₁
  let K_tot : ℕ := K_init + K_loop + 100
  -- Choose `e_sub` so `M.scale < (Φ.scale + 1) ^ e_sub` and `e_top` so every workspace value
  -- fits in `logWidth e_top Φ.scale`:
  let e_sub : ℕ := 2 * k + 2
  let C_fit_big : ℕ := quadCFitBig F k K_mm
  let e_top : ℕ := Nat.log 2 (C_fit_big + 1) + 2 + (k + 1)
  let kW_outer : ℕ := max ((max kW_mm 3) * e_sub + 1) (max e_top 4)
  -- Prove `MaxCSPSetAtRate F k γ₁`, then weaken to `γ` via `MaxCSPSetAtRate.mono`:
  refine MaxCSPSetAtRate.mono hγ₁_le ?_
  refine ⟨kW_outer, r_mm + 8 + quadBankSize F k, quadMaxCSPProg F k hk sub,
    fun x _ ↦ if x.inst.n = 0 then 4 * (encodeCSPInstance x.inst).length + 32
      else K_tot * ⌈(x.inst.n : ℝ) ^ γ₁⌉₊,
    2 * K_tot, by dsimp [kW_outer]; omega,
    by dsimp [K_tot, K_init]; have := quadKInit_ge F k; omega,
    fun x w hw hfit_inp ↦ ?_, fun x w hn _ ↦ ?_⟩
  · -- Execution + step-count bound for `quadMaxCSPProg F k hk sub` on `x` at width `w`:
    let Φ := x.inst; let n := Φ.n; let m := Φ.constraints.length
    let inp := encodeCSPInstance Φ
    let R_big := r_mm + 8 + quadBankSize F k
    have hR8 : r_mm + 8 < R_big := by dsimp only [R_big]; rw [quadBankSize_eq_add]; omega
    let fB := quadStepBank F k r_mm
    have hfB_inj : fB.Injective := quadStepBank_injective F k r_mm
    have hS_ge3 : 3 ≤ Φ.scale := Φ.three_le_scale
    have hw_sub_base : logWidth ((max kW_mm 3) * e_sub + 1) Φ.scale ≤ w :=
      (logWidth_mono (le_max_left _ _) le_rfl).trans hw
    have hw_top : logWidth e_top Φ.scale ≤ w :=
      (logWidth_mono (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl).trans hw
    have hw_4 : logWidth 4 Φ.scale ≤ w :=
      (logWidth_mono (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl).trans hw
    have hw1 : 1 ≤ w := by
      have : 1 ≤ logWidth 4 Φ.scale := by unfold logWidth; omega
      omega
    have hf2 : Fits w 2 :=
      (fits_of_lt_pow (k := 4) (n := Φ.scale) (by
        calc 2 < 4 ^ 4 := by decide
          _ ≤ (Φ.scale + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4)).mono hw_4
    have hfit_big : Fits w (C_fit_big * Φ.scale ^ (k + 1)) := by
      have hS1 : Φ.scale + 1 ≤ 2 ^ (Nat.log 2 Φ.scale + 1) :=
        Nat.lt_pow_succ_log_self Nat.one_lt_two Φ.scale
      have hC1 : C_fit_big + 1 ≤ 2 ^ (Nat.log 2 (C_fit_big + 1) + 1) :=
        (Nat.lt_pow_succ_log_self Nat.one_lt_two (C_fit_big + 1)).le
      have hlt : C_fit_big * Φ.scale ^ (k + 1) < 2 ^ logWidth e_top Φ.scale := by
        unfold logWidth
        have h1 : 1 ≤ Nat.log 2 Φ.scale + 1 := Nat.succ_pos _
        have h2 : (Nat.log 2 (C_fit_big + 1) + 1) + (k + 1) * (Nat.log 2 Φ.scale + 1) ≤
            e_top * (Nat.log 2 Φ.scale + 1) := by
          dsimp only [e_top]; clear * - h1; nlinarith
        calc C_fit_big * Φ.scale ^ (k + 1)
            ≤ C_fit_big * (Φ.scale + 1) ^ (k + 1) :=
              Nat.mul_le_mul_left C_fit_big (Nat.pow_le_pow_left (Nat.le_succ _) _)
          _ < (C_fit_big + 1) * (Φ.scale + 1) ^ (k + 1) := by
              have hsp : 0 < (Φ.scale + 1) ^ (k + 1) := Nat.pow_pos (by omega)
              conv_rhs => rw [Nat.add_mul, Nat.one_mul]
              omega
          _ ≤ 2 ^ (Nat.log 2 (C_fit_big + 1) + 1) *
                (2 ^ (Nat.log 2 Φ.scale + 1)) ^ (k + 1) :=
              Nat.mul_le_mul hC1 (Nat.pow_le_pow_left hS1 _)
          _ = 2 ^ ((Nat.log 2 (C_fit_big + 1) + 1) + (k + 1) * (Nat.log 2 Φ.scale + 1)) := by
              rw [← pow_mul, ← pow_add, Nat.mul_comm (Nat.log 2 Φ.scale + 1)]
          _ ≤ 2 ^ (e_top * (Nat.log 2 Φ.scale + 1)) := Nat.pow_le_pow_right (by decide) h2
      exact (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hw_top))
    have hbb : ∀ v ≤ C_fit_big * Φ.scale ^ (k + 1), Fits w v := fun _ hv ↦ hfit_big.of_le hv
    by_cases hnk : n < k
    · -- Small case `n < k`: `M = 0` iterations, `initCode` zeroes memory and outputs `0`:
      have hlen_le : inp.length ≤ 2 + (R_max + 1) * m := length_encodeCSPInstance_le Φ
      have hfit_lt : Fits w (inp.length + k + 5) := hbb _ (by
        have hm_le : m ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
        have hRm : R_max ≤ 2 := har
        have hsp : Φ.scale ≤ Φ.scale ^ (k + 1) := by
          calc Φ.scale = Φ.scale ^ 1 := (pow_one _).symm
            _ ≤ Φ.scale ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hC_ge : 500 * (k + 1) ^ 2 ≤ C_fit_big := by
          have h2 : 500 * (k + 1) ^ 2 ≤ 500 * (k + 1) ^ 2 * (F.length + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          dsimp only [C_fit_big]; rw [quadCFitBig_eq]; omega
        have h1 : k + 1 ≤ (k + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        have hlen3 : inp.length ≤ 2 + 3 * Φ.scale := by
          have := Nat.mul_le_mul (Nat.add_le_add_right hRm 1) hm_le; omega
        have h500 : 500 * (k + 1) ≤ 500 * (k + 1) ^ 2 := Nat.mul_le_mul_left 500 h1
        have h500s : (3 + (k + 7)) * Φ.scale ≤ 500 * (k + 1) ^ 2 * Φ.scale :=
          Nat.mul_le_mul_right _ (by omega)
        have hks : k + 7 ≤ (k + 7) * Φ.scale := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.add_mul] at h500s
        exact (by omega : inp.length + k + 5 ≤ 500 * (k + 1) ^ 2 * Φ.scale).trans
          (Nat.mul_le_mul hC_ge hsp))
      obtain ⟨y0, ey0, hy0_m, hy0_1, hy0_2, hy0_3⟩ := exec_quadInitCode0_lt hk Φ hnk hfit_lt
      have e_init_big : ExecWithin w (quadInitCode F k hk r_mm) (.init inp)
          (y0.extend fB (.init inp)) (4 * inp.length + 25) := by
        simpa only [quadInitCode_eq] using ey0.rename hfB_inj (x := (Data.init inp : Data R_big))
      have hval0 : maxCSPVal k Φ = 0 := (maxCSPVal_and_minCSPVal_eq_zero_of_lt Φ hnk).1
      obtain ⟨tot, hexec, htot_le⟩ :=
        executes_loopEvenSubroutineProg (r := r_mm) (R := R_big) (w := w) (M := 0) (oddLogBase := 1)
          (T_init := 4 * inp.length + 25) (T_final := 1) (ans := 0)
          (T_prep := fun _ ↦ 0) (N_sub := fun _ ↦ 0) (L_inp := fun _ ↦ 0) (T_post := fun _ ↦ 0)
          (by omega) hw1 (by decide) sub (quadInitCode F k hk r_mm) (quadPrepCall F k hk r_mm)
          (quadPostCall F k hk r_mm) (quadFinalCode F k r_mm)
          ⟨r_mm + 8, hR8⟩ inp hf2
          (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
          (fun _ z ↦ z.regs ⟨r_mm + 8, hR8⟩ = 0)
          (fun _ z hz ↦ by simp [Data.set_regs, hz])
          ⟨y0.extend fB (.init inp), e_init_big,
            ⟨fun a ↦ by rw [Data.extend_mem]; exact hy0_m _,
             fun b _ ↦ by rw [Data.extend_mem]; exact hy0_m _,
             (Data.extend_regs_of_eq hfB_inj y0 _ (qR 1) ⟨r_mm + 6, by omega⟩ rfl).trans
               hy0_1⟩,
            (Data.extend_regs_of_eq hfB_inj y0 _ (qR 3)
              ⟨r_mm + 8, hR8⟩ rfl).trans hy0_3,
            fun h ↦ absurd h (Nat.lt_irrefl 0),
            fun _ ↦ (Data.extend_regs_of_eq hfB_inj y0 _ (qR 2) ⟨r_mm + 7, by omega⟩
              rfl).trans hy0_2⟩
          (fun _ h ↦ absurd h (Nat.not_lt_zero _))
          (fun xEnd _ hxEnd ↦ by
            obtain ⟨yf, eyf, hyf3⟩ := exec_quadFinalCode0 (F := F) (k := k) (w := w) (xEnd.comap fB)
            refine ⟨yf.extend fB xEnd, eyf.rename hfB_inj, ?_⟩
            rw [Data.extend_regs_of_eq hfB_inj yf xEnd (qR 3)
              ⟨r_mm + 8, hR8⟩ rfl,
              hyf3, Data.comap_regs]
            exact hxEnd)
      dsimp only; rw [hval0]
      refine ⟨tot, hexec, ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at htot_le
      by_cases hn0 : n = 0
      · simp only [Φ, n] at hn0 ⊢; rw [ite_eq_left hn0]; omega
      · rw [ite_eq_right hn0]
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hm_le : m ≤ F.length * n ^ 2 := by
          have h1 := card_nodup_constraints_le x hn1
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 har))
        have hlen_n2 : 4 * inp.length + 32 ≤ K_tot * n ^ 2 := by
          have hRm : R_max ≤ 2 := har
          have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
          have hK_ge : 20 * (F.length + 1) + 100 ≤ K_tot := by
            dsimp only [K_tot, K_init]; have := quadKInit_ge F k; omega
          have hlen3 : inp.length ≤ 2 + 3 * (F.length * n ^ 2) := by
            have := Nat.mul_le_mul (Nat.add_le_add_right hRm 1) hm_le; omega
          have h12 : 4 * inp.length + 32 ≤ (20 * (F.length + 1) + 100) * n ^ 2 := by
            have h40 : 40 ≤ 100 * n ^ 2 := by omega
            have h12f : 12 * (F.length * n ^ 2) ≤ 20 * (F.length + 1) * n ^ 2 := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul]; omega
          exact h12.trans (Nat.mul_le_mul_right _ hK_ge)
        have hn2_le_ceil : n ^ 2 ≤ ⌈(n : ℝ) ^ γ₁⌉₊ := by
          have h2_le_γ₁ : (2 : ℝ) ≤ γ₁ := le_trans h2_le_γ' hγ'_lt_γ₁.le
          have hle : ((n ^ 2 : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) :=
            calc ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by norm_cast
              _ ≤ (n : ℝ) ^ γ₁ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) h2_le_γ₁
              _ ≤ (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) := Nat.le_ceil _
          exact_mod_cast hle
        exact htot_le.trans (hlen_n2.trans (Nat.mul_le_mul_left K_tot hn2_le_ceil))
    · -- Main case `k ≤ n` (`3 ≤ k ≤ n`):
      have hkn : k ≤ n := Nat.le_of_not_lt hnk
      have hn1 : 1 ≤ n := by omega
      have hfit_init : Fits w ((4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k *
          (Φ.scale + 3) ^ k) := hbb _ (by
        have hS3 : Φ.scale + 3 ≤ 4 * Φ.scale := by omega
        have hpow : (Φ.scale + 3) ^ k ≤ 4 ^ k * Φ.scale ^ k := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hS3 k
        have hpow1 : Φ.scale ^ k ≤ Φ.scale ^ (k + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        calc (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k
            ≤ (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k *
                (4 ^ k * Φ.scale ^ (k + 1)) :=
              Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul_left _ hpow1))
          _ = ((4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * 4 ^ k) *
                Φ.scale ^ (k + 1) := by ring
          _ ≤ C_fit_big * Φ.scale ^ (k + 1) :=
              Nat.mul_le_mul_right _ (by dsimp only [C_fit_big, R_max]; rw [quadCFitBig_eq]; omega))
      obtain ⟨D, P, y0, hD2, hP_eq, hnP, hDprev, ey0, hstat0, hy0_even, hy0_oddLog, hy0_z12,
        hy0_1, hy0_2, hy0_3, hy0_4, hy0_5, hy0_6, hy0_7, hy0_8, hy0_9, hy0_10, hy0_11, hy0_12,
        hy0_13, hy0_14, hy0_15, hy0_16, hy0_17, hy0_18, hy0_19, hy0_20, hy0_21, hy0_22, hy0_23,
        hy0_24, hy0_25⟩ := exec_quadInitCode0_ge hk har Φ hkn hfit_init
      let endDirty := inp.length + 1 + 2 * (n + 1) ^ 2
      let oddStart := 2 * endDirty + 1
      let sl := mkQuadSlots n m P k
      let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
      let D_cap := N2 * N3 + N1 * N3 + N1 * N2
      let oddLogBase := oddStart + 2 * sl.totalSlots
      let mem0 := y0.mem
      have hoddStart : oddStart % 2 = 1 := by dsimp [oddStart]; omega
      have hoddLog : oddLogBase % 2 = 1 := by dsimp [oddLogBase, oddStart]; omega
      have hstatic_fits0 : ∀ s < sl.prev1, Fits w (mem0 (oddStart + 2 * s)) :=
        fun s _ ↦ (ey0.bounded (Runs.bounded_init (p := ([] : Program .standard _))
          (Relation.RelatesInSteps.refl (State.init inp)) hfit_inp)).2 (oddStart + 2 * s)
      have hP_lt2n : P < 2 * n := by
        rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ]; omega
      have hP_pos : 0 < P := by rw [hP_eq]; exact Nat.two_pow_pos D
      have hDcap_pos : 0 < D_cap := by
        have : 0 < N1 * N2 := Nat.mul_pos (Nat.pow_pos hP_pos) (Nat.pow_pos hP_pos)
        dsimp [D_cap]; omega
      -- Pure simulation termination, optimality, and `O(D * P^{γ'})` work bound:
      let run := quadSimRun Φ D P k oddStart hk mem0
      obtain ⟨M, hinv_M, hct_M, hM0, hstrict_M, hopt_M⟩ :=
        quadSim_terminates_and_optimal hk har x mem0 hstat0
      have hM_pos : 0 < M := by
        by_contra h0; have hM_eq : M = 0 := by omega
        rw [hM_eq] at hM0
        rw [quadSimRun_zero, quadSimInit_ctrl_cont] at hM0
        exact Nat.one_ne_zero hM0
      -- Per-iteration schedules for `executes_loopEvenSubroutineProg`:
      let childOf (t : ℕ) : Box3 :=
        quadChildBoxOf k ((run t).prevBoxes.getD (run t).ctrl.bIdx (0, 0, 0)) (run t).ctrl.cIdx
      let matOf (t : ℕ) : RectMatMulInstance :=
        quadChildMat Φ P k oddStart hk mem0 (childOf t) (run t).ctrl.sNext
          (run t).ctrl.w12 (run t).ctrl.w23
      let T_prep (t : ℕ) : ℕ :=
        let p := (run t).ctrl.sNext ^ quadA1 k
        let q := (run t).ctrl.sNext ^ quadA2 k
        let r := (run t).ctrl.sNext ^ quadA3 k
        (12 * k * k + 2 * k + 90) * ((p + 1) * (q + 1) + (q + 1) * (r + 1)) + 2 * k + 120
      let L_inp (t : ℕ) : ℕ := (encodeRectMatMul (matOf t)).length
      let N_sub (t : ℕ) : ℕ := time_mm (matOf t) (w - 1)
      let T_post (t : ℕ) : ℕ :=
        let p := (run t).ctrl.sNext ^ quadA1 k
        let r := (run t).ctrl.sNext ^ quadA3 k
        1 + ((p * (r * C_in + 2 * k + 30) + 10) + 75 +
          (42 * quadSimCommitCost Φ D P k oddStart hk mem0 (run t) + 55))
      -- Common scale / fit inequalities for `Φ`, `P`, `sl.totalSlots`, `oddStart`, `matOf t`:
      obtain ⟨hsub_width, hNsub_bd, hfit_iter_all, hf_log, hf_inp⟩ :=
        quad_fit_bounds hk har x mem0 time_mm hD2 hP_eq hDprev hS_ge3 hγ'_lt_γ₁ hγ₁_le_k1
          hw_sub_base hK_mm_bd hfit_big hinv_M hct_M
      -- Run `executes_loopEvenSubroutineProg` for `M` iterations:
      let T_init_ge := C_p1 * (m + 1) + 18 * (n + 1) ^ 2 + 4 * endDirty + 12 * n +
        T_s * (N1 + N2 + N3 + 3) +
        20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
          2 * quadNodeShift m (quadA3 k) + 9) + 84 * D_cap + 5 * k + 330
      have e_init_big : ExecWithin w (quadInitCode F k hk r_mm) (.init inp)
          (y0.extend fB (.init inp)) T_init_ge := by
        simpa only [quadInitCode_eq] using ey0.rename hfB_inj (x := (Data.init inp : Data R_big))
      -- Instantiate `executes_loopEvenSubroutineProg`!
      suffices hloop : ∃ tot,
          Executes w (quadMaxCSPProg F k hk sub) (.init inp) (maxCSPVal k Φ) tot ∧
          tot ≤ T_init_ge + ((Finset.range M).sum fun t ↦
            T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30) + 1 + 6 by
        obtain ⟨tot, hexec, htot_le⟩ := hloop
        dsimp only; refine ⟨tot, hexec, ?_⟩
        have hn0 : n ≠ 0 := by omega
        rw [ite_eq_right hn0]
        exact quad_time_bound hk har x mem0 N_sub hn1 hD2 hP_eq hDprev hom_lt_γ' hγ'_lt_γ₁
          hstat0 hinv_M hct_M hstrict_M hNsub_bd htot_le
      refine executes_loopEvenSubroutineProg (r := r_mm) (R := R_big) (w := w) (M := M)
        (oddLogBase := oddLogBase) (T_init := T_init_ge) (T_final := 1)
        (ans := maxCSPVal k Φ) (T_prep := T_prep) (N_sub := N_sub) (L_inp := L_inp)
        (T_post := T_post) (by omega) hw1 hoddLog sub
        (quadInitCode F k hk r_mm) (quadPrepCall F k hk r_mm) (quadPostCall F k hk r_mm)
        (quadFinalCode F k r_mm) ⟨r_mm + 8, hR8⟩
        inp hf2 hf_log hf_inp
        (fun t z ↦ QuadMachineMatch Φ D P k oddStart r_mm mem0 (run t) z)
        (fun t z hz ↦ by
          have hcomap : (z.set ⟨r_mm + 2, by omega⟩ 0).comap fB = z.comap fB := by
            cases z; simp only [Data.set, Data.comap]; congr 1; funext j
            exact Function.update_of_ne (quadBank_ne_r2 F k r_mm j) 0 _
          exact ⟨hz.static_agree, by rw [hcomap]; exact hz.ctrl_eq,
            by rw [hcomap]; exact hz.best_eq, by rw [hcomap]; exact hz.r_n,
            by rw [hcomap]; exact hz.r_m, by rw [hcomap]; exact hz.r_os,
            by rw [hcomap]; exact hz.r_pe, by rw [hcomap]; exact hz.r_ns,
            by rw [hcomap]; exact hz.r_d, by rw [hcomap]; exact hz.r_p,
            by rw [hcomap]; exact hz.r_n1, by rw [hcomap]; exact hz.r_n2,
            by rw [hcomap]; exact hz.r_n3, by rw [hcomap]; exact hz.r_dc,
            by rw [hcomap]; exact hz.r_1, by rw [hcomap]; exact hz.r_0,
            hz.diag_inv, hz.prev_agree, hz.act_agree, hz.diag_agree⟩)
        ?_ ?_ ?_
      · -- `hinit` for `executes_loopEvenSubroutineProg`:
        let x0 : Data R_big := y0.extend fB (.init inp)
        have hx0_comap : x0.comap fB = y0 := Data.comap_extend hfB_inj y0 (.init inp)
        have hx0_mem : x0.mem = mem0 := Data.extend_mem fB y0 (.init inp)
        refine ⟨x0, e_init_big,
          ⟨by rw [hx0_mem]; exact hy0_even, by rw [hx0_mem]; exact hy0_oddLog,
           (Data.extend_regs_of_eq hfB_inj y0 _ (qR 1) ⟨r_mm + 6, by omega⟩ rfl).trans
             hy0_1⟩,
          ?_,
          fun _ ↦ by
            rw [Data.extend_regs_of_eq hfB_inj y0 _ (qR 2) ⟨r_mm + 7, by omega⟩ rfl, hy0_2]
            decide,
          fun h0 ↦ absurd h0 (Nat.ne_of_gt hM_pos)⟩
        have hrun0 : run 0 = quadSimInit P := rfl
        have hy0_z12' : ∀ s < 12 * D_cap, mem0 (oddStart + 2 * (sl.prev1 + s)) = 0 := hy0_z12
        rw [hrun0]
        refine ⟨fun s _ ↦ congrFun hx0_mem _,
          by rw [hx0_comap]; exact ⟨hy0_2, hy0_10, hy0_12, hy0_13, hy0_14, hy0_15, hy0_16,
               hy0_17, hy0_18, hy0_19⟩,
          by rw [hx0_comap]; exact hy0_3, by rw [hx0_comap]; exact hy0_4,
          by rw [hx0_comap]; exact hy0_5, by rw [hx0_comap]; exact hy0_6,
          by rw [hx0_comap]; exact hy0_7, by rw [hx0_comap]; exact hy0_8,
          by rw [hx0_comap]; exact hy0_9, by rw [hx0_comap]; exact hy0_11,
          by rw [hx0_comap]; exact hy0_20, by rw [hx0_comap]; exact hy0_21,
          by rw [hx0_comap]; exact hy0_22, by rw [hx0_comap]; exact hy0_23,
          by rw [hx0_comap]; exact hy0_24, by rw [hx0_comap]; exact hy0_25,
          ?_, fun _ j hj ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun idx hidx ↦ ?_⟩
        · rw [hx0_mem]
          have hseen0 : ∀ idx < D_cap, mem0 (oddStart + 2 * (sl.diagSeen + idx)) = 0 :=
            fun idx hidx ↦ by
              have heq : sl.diagSeen + idx = sl.prev1 + (6 * D_cap + idx) := by
                simp only [sl, mkQuadSlots_diagSeen, mkQuadSlots_prev1, D_cap, N1, N2, N3]; ring
              rw [heq]; exact hy0_z12' (6 * D_cap + idx) (by omega)
          exact ⟨Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun idx hidx ↦ ⟨⟨fun h1 ↦ absurd ((hseen0 idx hidx).symm.trans h1) (by decide),
              fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _)⟩,
              by rw [hseen0 idx hidx]; exact Nat.zero_le 1⟩,
            fun idx hidx h1 ↦ absurd ((hseen0 idx hidx).symm.trans h1) (by decide)⟩
        · simp only [quadSimInit_prevBoxes, List.length_singleton] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          dsimp only; rw [hx0_mem]
          have e1 : mem0 (oddStart + 2 * (sl.prev1 + 0)) = 0 := hy0_z12' 0 (by omega)
          have e2 : mem0 (oddStart + 2 * (sl.prev2 + 0)) = 0 := by
            rw [show sl.prev2 + 0 = sl.prev1 + D_cap from by
              simp only [sl, mkQuadSlots_prev2, mkQuadSlots_prev1, D_cap, N1, N2, N3]; ring]
            exact hy0_z12' D_cap (by omega)
          have e3 : mem0 (oddStart + 2 * (sl.prev3 + 0)) = 0 := by
            rw [show sl.prev3 + 0 = sl.prev1 + 2 * D_cap from by
              simp only [sl, mkQuadSlots_prev3, mkQuadSlots_prev1, D_cap, N1, N2, N3]; ring]
            exact hy0_z12' (2 * D_cap) (by omega)
          exact Prod.ext e1 (Prod.ext e2 e3)
        · change idx < D_cap at hidx
          dsimp only; rw [hx0_mem]
          have h0 : mem0 (oddStart + 2 * (sl.diagSeen + idx)) = 0 := by
            rw [show sl.diagSeen + idx = sl.prev1 + (6 * D_cap + idx) from by
              simp only [sl, mkQuadSlots_diagSeen, mkQuadSlots_prev1, D_cap, N1, N2, N3]; ring]
            exact hy0_z12' (6 * D_cap + idx) (by omega)
          exact ⟨⟨fun _ ↦ rfl, fun _ ↦ h0⟩, fun _ hb ↦ by cases hb⟩
      · -- `hcall` for `executes_loopEvenSubroutineProg`:
        intro t ht z hclean hmatch _
        have hstep_run : quadSimStep Φ D P k oddStart hk mem0 (run t) = run (t + 1) := by
          change quadSimStep Φ D P k oddStart hk mem0
            ((quadSimStep Φ D P k oddStart hk mem0)^[t] (quadSimInit P)) =
            (quadSimStep Φ D P k oddStart hk mem0)^[t + 1] (quadSimInit P)
          rw [Function.iterate_succ_apply']
        have hinv_next : QuadSimInv x D P k oddStart hk mem0
            (quadSimStep Φ D P k oddStart hk mem0 (run t)) := by
          rw [hstep_run]; exact hinv_M (t + 1) ht
        obtain ⟨subInp, x_prep, hlen_sub, hfit_sub, ex_prep, hxp_e, hxp_o, hxp_6, t_s, m_s,
          subVal, hms_le, hruns_s, hhalt_s, hpost⟩ :=
          quad_call_step hk har x mem0 sub time_mm hP_eq hoddStart hw1 hf2 hstat0 hstatic_fits0
            hsub_comp (run t) (hinv_M t ht.le) (hct_M t ht) hinv_next (hsub_width t ht)
            hfit_iter_all z hclean hmatch
        refine ⟨subInp, x_prep, hlen_sub, hfit_sub, ex_prep, hxp_e, hxp_o, hxp_6, t_s, m_s,
          subVal, hms_le, hruns_s, hhalt_s, fun y_sub h4 he ho h5 h6 h8 ↦ ?_⟩
        obtain ⟨y_post, e_post, hyp_e, hyp_o, hyp_3, hyp_5, hyp_6, hclean_next⟩ :=
          hpost y_sub h4 he ho h5 h6 h8
        refine ⟨y_post, e_post, hyp_e, hyp_o, hyp_3, hyp_5, hyp_6, fun z_clean hc hoz hrz ↦ ?_⟩
        have hzm : QuadMachineMatch Φ D P k oddStart r_mm mem0 (run (t + 1)) z_clean := by
          rw [← hstep_run]; exact hclean_next z_clean hc hoz hrz
        refine ⟨hzm, fun ht1 ↦ ?_, fun ht1 ↦ ?_⟩
        · have hc1 : (run (t + 1)).ctrl.cont = 1 := hct_M (t + 1) ht1
          have hr7 : z_clean.regs ⟨r_mm + 7, by omega⟩ = (run (t + 1)).ctrl.cont := hzm.ctrl_eq.1
          rw [hr7, hc1]; decide
        · have hr7 : z_clean.regs ⟨r_mm + 7, by omega⟩ = (run (t + 1)).ctrl.cont := hzm.ctrl_eq.1
          rw [hr7, ht1, hM0]
      · -- `hfinal` for `executes_loopEvenSubroutineProg`:
        intro xEnd _ hmatch
        obtain ⟨yf, eyf, hyf3⟩ := exec_quadFinalCode0 (F := F) (k := k) (w := w) (xEnd.comap fB)
        refine ⟨yf.extend fB xEnd, eyf.rename hfB_inj, ?_⟩
        rw [Data.extend_regs_of_eq hfB_inj yf xEnd (qR 3)
          ⟨r_mm + 8, hR8⟩ rfl,
          hyf3, hmatch.best_eq, hopt_M]
  · -- Time bound `≤ (2 * K_tot) * n ^ γ₁` for `1 ≤ x.inst.n`:
    have hn0 : x.inst.n ≠ 0 := by omega
    dsimp only; rw [ite_eq_right hn0]
    have h1 : (1 : ℝ) ≤ (x.inst.n : ℝ) ^ γ₁ :=
      Real.one_le_rpow (by exact_mod_cast hn) hγ₁_nn
    have hceil : (⌈(x.inst.n : ℝ) ^ γ₁⌉₊ : ℝ) ≤ 2 * (x.inst.n : ℝ) ^ γ₁ := by
      have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (x.inst.n : ℝ) ^ γ₁)
      linarith
    have hK_nn : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
    push_cast
    calc (K_tot : ℝ) * (⌈(x.inst.n : ℝ) ^ γ₁⌉₊ : ℝ)
        ≤ (K_tot : ℝ) * (2 * (x.inst.n : ℝ) ^ γ₁) := mul_le_mul_of_nonneg_left hceil hK_nn
      _ = 2 * (K_tot : ℝ) * (x.inst.n : ℝ) ^ γ₁ := by ring

/-- **Theorem 4.3(2)** (`article.tex:174, 480`, `minCSP_k(F)`): for any Boolean constraint family
`F` with `familyMaxArity F ≤ 2`, any `3 ≤ k`, and any `γ > quadOmega k`, `minCSP_k(F)` on
duplicate-free constraint sets is solvable in `O(n^γ)` instructions on `Cslib.WordRAM`. -/
theorem minCSPSetAtRate_of_familyMaxArity_le_two {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (hγ : quadOmega k < γ) :
    MinCSPSetAtRate F k γ := by
  obtain ⟨h2, _, _, _, _⟩ := quadOmega_bounds hk
  exact (maxCSPSetAtRate_neg_iff_minCSPSetAtRate (by linarith)).mp
    (maxCSPSetAtRate_of_familyMaxArity_le_two hk
      (by rwa [familyMaxArity_negConstraintFamily]) hγ)

end Papers.arxiv_2505_17314

end
